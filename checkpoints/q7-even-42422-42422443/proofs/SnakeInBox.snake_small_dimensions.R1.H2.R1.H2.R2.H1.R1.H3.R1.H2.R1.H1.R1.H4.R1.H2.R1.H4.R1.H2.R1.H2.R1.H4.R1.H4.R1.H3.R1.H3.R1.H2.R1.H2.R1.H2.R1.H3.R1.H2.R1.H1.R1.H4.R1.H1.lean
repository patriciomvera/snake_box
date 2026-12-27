import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s35021 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178809) (lf 936853187104210980) (lf 90117)) (node (lf 8486322024707295297670) (lf 1026943867054456839) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198019) (lf 1080977172749467706) (lf 13893198019) (lf 13893198019)) (node (lf 135805189808295) (lf 124808529952848) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11476770955) (lf 3342697) (lf 127558248530024) (lf 11476770955)) (node (lf 3288719401) (lf 927841584031383596) (lf 3288719401) (lf 3288719401)) (node (lf 53331750395977) (lf 9298140911126400680014) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449927727) (lf 7969885229540465754124) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182836929063844724740) (lf 927837189810274350) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802505339063) (lf 1080976072432517166) (lf 135802505339063) (lf 135802505339063)) (node (lf 122609976631495) (lf 1144046262183510118) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007221) (lf 846764700808249364) (lf 2007221) (lf 2007221))) (node (node (lf 14832279693) (lf 1144016568860000314) (lf 14832279693) (lf 14832279693)) (node (lf 13624713411) (lf 8486511179185817124916) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612375) (lf 1022418281220735008) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114734817) (lf 1044957169407819798) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 1597575) (lf 3227973) (lf 972880885416919088) (lf 1597575)) (node (lf 11879653541) (lf 1035953267681312868) (lf 11879653541) (lf 11879653541)) (node (lf 114912724082885) (lf 1080987068354265146) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145189) (lf 124809469542470) (lf 16175145189) (lf 16175145189))) (node (node (lf 1171471) (lf 3391869) (lf 999913479639531588) (lf 1171471)) (node (lf 3691405347) (lf 1135019264605519916) (lf 3691405347) (lf 3691405347)) (node (lf 132506252353741) (lf 8265123247394833252438) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194321) (lf 6493974567954688507918) (lf 16175194321) (lf 16175194321))) (node (node (lf 963870385950048390) (lf 837768490630152197) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655833) (lf 9371927869829187059758) (lf 3825655833) (lf 3825655833)) (node (lf 6510288921) (lf 1022431474018287628) (lf 6510288921) (lf 6510288921)) (node (lf 17114783959) (lf 882808890990297108) (lf 17114783959) (lf 17114783959))) (node (node (lf 123156108083344) (lf 1135019265209892940) (lf 123156108083344) (lf 123156108083344)) (node (lf 1026932878649892996) (lf 1080966177364590646) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1585320401323098144) (lf 124807321780260) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3326217) (lf 7969786161343779700768) (lf 3326217) (lf 3326217)))) (node (node (node (lf 188423) (lf 3490133) (lf 990895284463304760) (lf 188423)) (node (lf 26941055131661) (lf 1144040758115811430) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 8043744298613848326220) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958125) (lf 6493893502061884063756) (lf 1958125) (lf 1958125))) (node (node (lf 3288473615) (lf 98964972404780) (lf 3288473615) (lf 3288473615)) (node (lf 11363716797751741530132) (lf 1135026961187029036) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14430134467) (lf 1144046261109768278) (lf 14430134467) (lf 14430134467)) (node (lf 958515) (lf 855785093800067086) (lf 958515) (lf 958515))) (node (node (lf 10805780629) (lf 927841584031383557) (lf 10805780629) (lf 10805780629)) (node (lf 1414197357163462698) (lf 9297978767246163886132) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 14832853195) (lf 1022435872199081998) (lf 14832853195) (lf 14832853195)) (node (lf 1040507) (lf 6493974572352735019030) (lf 1040507) (lf 1040507))) (node (node (lf 88253503491431971867082756) (lf 131955220848718) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489772093574) (lf 9371909859828724056118) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15101272273) (lf 1022418282294476848) (lf 15101272273) (lf 15101272273)) (node (lf 3490079) (lf 990895282852692000) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1646727) (lf 3375457) (lf 118760008024152) (lf 1646727)) (node (lf 105015240155279) (lf 927837185984806956) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609439695047) (lf 1080989268585513036) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389501029) (lf 7969714092754625363980) (lf 8389501029) (lf 8389501029))) (node (node (lf 14027071633) (lf 126450682658821) (lf 14027071633) (lf 14027071633)) (node (lf 9002839869819446395028) (lf 8043591159733843034158) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308438262308438036) (lf 1080989269927690336) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 2056419) (lf 999907978457432078) (lf 2056419) (lf 2056419))) (node (node (lf 1319053) (lf 1144014369970962486) (lf 1319053) (lf 1319053)) (node (lf 140200551866543) (lf 8043708256622689763380) (lf 140200551866543) (lf 140200551866543)) (node (lf 8389369933) (lf 1044959918052671508) (lf 8389369933) (lf 8389369933)) (node (lf 16980484285) (lf 104466222333974) (lf 16980484285) (lf 16980484285))) (node (node (lf 88858040197222780681601030) (lf 1135024762902249558) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012103) (lf 1080990366620762166) (lf 15638012103) (lf 15638012103)) (node (lf 107598678076771388835266596) (lf 122058139525176) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359023) (lf 999907979665391648) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 286731) (lf 3391803) (lf 855780697364103206) (lf 286731)) (node (lf 3825541159) (lf 131956428505093) (lf 3825541159) (lf 3825541159)) (node (lf 14698504331) (lf 8265105217603160948794) (lf 14698504331) (lf 14698504331)) (node (lf 9076843046387410583718) (lf 15235530942) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 13624270987) (lf 3285391) (lf 122059079794758) (lf 13624270987)) (node (lf 132503030849705) (lf 1035927976698888236) (lf 132503030849705) (lf 132503030849705)) (node (lf 12396644407632502259728) (lf 1080987069696442446) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16175194343) (lf 8117540246923703418892) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 1026916381478387758) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 1080977171944161326) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976533143) (lf 124809066274904) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 7674566191972782178324) (lf 2023543) (lf 2023543))) (node (node (lf 2214780943) (lf 963882479503720524) (lf 2214780943) (lf 2214780943)) (node (lf 14161633475) (lf 9298185932829023305780) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926708973774) (lf 1022424878290599968) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 139654890127584) (lf 7305649331493499338784) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 1597587) (lf 3375437) (lf 972881984928546864) (lf 1597587)) (node (lf 15637815465) (lf 1135032459483644004) (lf 15637815465) (lf 15637815465)) (node (lf 121509793849485) (lf 9298185936127558189114) (lf 121509793849485) (lf 121509793849485)) (node (lf 909421) (lf 1022438075651555408) (lf 909421) (lf 909421))) (node (node (lf 5301985295) (lf 3506557) (lf 8117540278809540624454) (lf 5301985295)) (node (lf 12148170915) (lf 1026933971449659436) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353681) (lf 9298140915524447191126) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856721) (lf 7674566188674247294990) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3825410071) (lf 1026919680147488820) (lf 3825410071) (lf 3825410071)) (node (lf 101717107974297) (lf 9371954891426951331886) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564384921) (lf 1044959917515800588) (lf 14564384921) (lf 14564384921)) (node (lf 16577650871) (lf 122058408362004) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476967587) (lf 1144026464464650316) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 9298077847537477845046) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025212113) (lf 1022435873675477028) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326221) (lf 846777895753285664) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1237127) (lf 3473751) (lf 990896383974932536) (lf 1237127)) (node (lf 11068532859376786292772) (lf 138554572333180) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535523106831) (lf 9371909871923351961676) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941675) (lf 5903624713299868942348) (lf 1941675) (lf 1941675))) (node (node (lf 5435957261) (lf 112159112134700) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 131956428505132) (lf 101716973740197) (lf 101716973740197)) (node (lf 981902380672499858) (lf 9298167939321234718810) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 811059) (lf 122058408312846) (lf 811059) (lf 811059))) (node (node (lf 14563942553) (lf 963870384741597238) (lf 14563942553) (lf 14563942553)) (node (lf 12685107371) (lf 1080966177230372916) (lf 12685107371) (lf 12685107371)) (node (lf 14698569931) (lf 1022405086275698708) (lf 14698569931) (lf 14698569931)) (node (lf 2089211) (lf 7305631311597431685142) (lf 2089211) (lf 2089211))) (node (node (lf 99517145063587) (lf 1144027563976278094) (lf 99517145063587) (lf 99517145063587)) (node (lf 5436416071) (lf 1080983769550897206) (lf 5436416071) (lf 5436416071)) (node (lf 8302034753247350751392) (lf 1022425978875985968) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3227941) (lf 891817190561988640) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646725) (lf 3490145) (lf 972885284268736580) (lf 1646725)) (node (lf 105015105904783) (lf 1135002771930857516) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532684431) (lf 1135039061183922252) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389500973) (lf 7231916387398939181068) (lf 8389500973) (lf 8389500973))) (node (node (lf 1543675923) (lf 16107233324) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 1080963977804431406) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104419557713788998) (lf 9298194964217533874272) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1859763) (lf 8117540248023215046670) (lf 1859763) (lf 1859763))) (node (node (lf 1548437) (lf 981886982274367546) (lf 1548437) (lf 1548437)) (node (lf 139650796044470) (lf 1080977172346814516) (lf 139650796044470) (lf 139650796044470)) (node (lf 14832853197) (lf 124807187447830) (lf 14832853197) (lf 14832853197)) (node (lf 1720444884832141422) (lf 990896381693231126) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 96218610196643) (lf 1035947767908483077) (lf 96218610196643) (lf 96218610196643)) (node (lf 14564335817) (lf 1144046258962284598) (lf 14564335817) (lf 14564335817)) (node (lf 9003074085041039229092) (lf 16845881532) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522863) (lf 999917875270189088) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 990896382766972966) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 1135030260326170720) (lf 7046766629) (lf 7046766629)) (node (lf 51132727140421) (lf 9298122885732774887482) (lf 51132727140421) (lf 51132727140421)) (node (lf 57731273498665) (lf 1022431477776384068) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 42334217707533) (lf 3424627) (lf 1044949475510779984) (lf 42334217707533)) (node (lf 1080961229026295952) (lf 963872580610506796) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 114912858316945) (lf 1080989268719730766) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718439) (lf 7674512145478718750734) (lf 17114718439) (lf 17114718439))) (node (node (lf 5838921751) (lf 131953072652295) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 1080981569990737966) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 1022405085738827788) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798679) (lf 6789140490831622602772) (lf 7986798679) (lf 7986798679))) (node (node (lf 19193315342) (lf 1026932871938015239) (lf 19193315342) (lf 19193315342)) (node (lf 6778626117) (lf 9371981916323250487348) (lf 6778626117) (lf 6778626117)) (node (lf 1144036915530088654) (lf 1022438072430329888) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3514795) (lf 8560027928508030550048) (lf 3514795) (lf 3514795)))) (node (node (node (lf 172037) (lf 3408207) (lf 8117450194722365145136) (lf 172037)) (node (lf 3959791659) (lf 1144039658738401380) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301325) (lf 9371981919621785370682) (lf 121510062301325) (lf 121510062301325)) (node (lf 892971) (lf 1022438076188426328) (lf 892971) (lf 892971))) (node (node (lf 783705509597364358) (lf 3408255) (lf 1044957172629045318) (lf 783705509597364358)) (node (lf 12282388627) (lf 1026938369496236076) (lf 12282388627) (lf 12282388627)) (node (lf 8855446076609906966672) (lf 9298167937122211463254) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507057660081) (lf 855774098683625486) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5972893717) (lf 131953476034612) (lf 5972893717) (lf 5972893717)) (node (lf 12416622761) (lf 1080990366083891246) (lf 12416622761) (lf 12416622761)) (node (lf 1558312547454246994) (lf 1022408384407977998) (lf 1558312547454246994) (lf 1558312547454246994)) (node (lf 2007273) (lf 972881983049498644) (lf 2007273) (lf 2007273))) (node (node (lf 12013887651) (lf 963883579015348302) (lf 12013887651) (lf 12013887651)) (node (lf 127007486189767) (lf 8265069186607118663734) (lf 127007486189767) (lf 127007486189767)) (node (lf 15101321425) (lf 1022418281623388198) (lf 15101321425) (lf 15101321425)) (node (lf 3227925) (lf 8117396142730743578656) (lf 3227925) (lf 3227925)))) (node (node (node (lf 204817) (lf 3342681) (lf 999907981276004408) (lf 204817)) (node (lf 26941189316623) (lf 139654083960958) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300615) (lf 1080983771027292236) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958059) (lf 7674521151578461880332) (lf 1958059) (lf 1958059))) (node (node (lf 9731956877) (lf 117656670355500) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447589) (lf 131956696973356) (lf 103916265447589) (lf 103916265447589)) (node (lf 6241853509) (lf 9298185953719744233562) (lf 6241853509) (lf 6241853509)) (node (lf 2056437) (lf 990896381156360206) (lf 2056437) (lf 2056437))) (node (node (lf 1794195) (lf 1026920779524898870) (lf 1794195) (lf 1794195)) (node (lf 9224227824150620029098) (lf 8043699249423435006004) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555817037) (lf 1022418280415428628) (lf 53332555817037) (lf 53332555817037)) (node (lf 14020088513050675347548) (lf 855774099220496406) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1026913085091496068) (lf 1026938371710943318) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973286981) (lf 8486511180285328752694) (lf 5973286981) (lf 5973286981)) (node (lf 1876195) (lf 1044959919931719728) (lf 1876195) (lf 1876195)) (node (lf 3211559) (lf 122058542678048) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1384601) (lf 3457381) (lf 122059079778374) (lf 1384601)) (node (lf 7010555477762724118670) (lf 918833285130780716) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781587041621250719886) (lf 8412679181188222074958) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175177933) (lf 7674674273965792755724) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013707411) (lf 139646903238700) (lf 12013707411) (lf 12013707411)) (node (lf 11437512781245968695318) (lf 7896044228741662457902) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 119311441748167) (lf 9372081019704308629600) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566565) (lf 1044957168870948878) (lf 8389566565) (lf 8389566565))) (node (node (lf 1810621) (lf 131953878056965) (lf 1810621) (lf 1810621)) (node (lf 21475295280) (lf 9371909858729212428340) (lf 21475295280) (lf 21475295280)) (node (lf 16980353229) (lf 1022435872735952918) (lf 16980353229) (lf 16980353229)) (node (lf 1720444884832141422) (lf 8117450180428713984022) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 100617059360931) (lf 131956026155098) (lf 100617059360931) (lf 100617059360931)) (node (lf 6107537483) (lf 8265060181606887161914) (lf 6107537483) (lf 6107537483)) (node (lf 1892455) (lf 124809066807384) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 846773497975144484) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 999920074696130598) (lf 1597573)) (node (lf 11342766245) (lf 1144037459110920199) (lf 11342766245) (lf 11342766245)) (node (lf 51132458639373) (lf 1080983769819332666) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638257893) (lf 1044959921273897028) (lf 15638257893) (lf 15638257893))) (node (node (lf 9887797121270329483268) (lf 3449251) (lf 1044956072580546652) (lf 9887797121270329483268)) (node (lf 1466419) (lf 1135009369000722476) (lf 1466419) (lf 1466419)) (node (lf 123709085573265) (lf 9298194954321929224270) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114718383) (lf 855766402102116366) (lf 17114718383) (lf 17114718383))) (node (node (lf 819738705199775878) (lf 1144009971790233646) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653868811560468630) (lf 8412697177994545545262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 124807187365900) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023655) (lf 7969822183543728963604) (lf 2023655) (lf 2023655))) (node (node (lf 6509830169) (lf 131955086630988) (lf 6509830169) (lf 6509830169)) (node (lf 918844288368394372) (lf 7600896327959819272246) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332555735073) (lf 1022408385884373028) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211529) (lf 6789194540624220913696) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1220741) (lf 3342673) (lf 999920075367219248) (lf 1220741)) (node (lf 11745452171) (lf 1135033558256893957) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629901) (lf 8265069198701746569292) (lf 130306960629901) (lf 130306960629901)) (node (lf 811083) (lf 124809469722716) (lf 811083) (lf 811083))) (node (node (lf 927837190347636870) (lf 3539327) (lf 1044957173300133968) (lf 927837190347636870)) (node (lf 1482805) (lf 1144031961552699436) (lf 1482805) (lf 1482805)) (node (lf 712787) (lf 9371972927815693402198) (lf 712787) (lf 712787)) (node (lf 16174948529) (lf 8117315068041846112270) (lf 16174948529) (lf 16174948529))) (node (node (lf 10268893333) (lf 837769595174993974) (lf 10268893333) (lf 10268893333)) (node (lf 1414197357163462698) (lf 9372080992216517935150) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 122610379350227) (lf 1022424877082640398) (lf 122610379350227) (lf 122610379350227)) (node (lf 1908921) (lf 999907978860085268) (lf 1908921) (lf 1908921))) (node (node (lf 29140078370853) (lf 1026933973664432206) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023109831) (lf 8043744286519220420662) (lf 127008023109831) (lf 127008023109831)) (node (lf 15101305049) (lf 1022425978204897318) (lf 15101305049) (lf 15101305049)) (node (lf 3293463) (lf 882808891795603488) (lf 3293463) (lf 3293463)))) (node (node (node (lf 79791760605869320014184452) (lf 3473755) (lf 8560280143281303289912) (lf 79791760605869320014184452)) (node (lf 105015240155307) (lf 1144052852877934716) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858267791) (lf 8486511192379956658252) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056363) (lf 846764700271378444) (lf 2056363) (lf 2056363))) (node (node (lf 10805715085) (lf 123154228576300) (lf 10805715085) (lf 10805715085)) (node (lf 134702591025301) (lf 1135033558256893996) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241689621) (lf 1135039062123446362) (lf 6241689621) (lf 6241689621)) (node (lf 2056439) (lf 8117450176030667472910) (lf 2056439) (lf 2056439))) (node (node (lf 14698373267) (lf 131953610252342) (lf 14698373267) (lf 14698373267)) (node (lf 16980091061) (lf 1080976072835170356) (lf 16980091061) (lf 16980091061)) (node (lf 68725718605901) (lf 1022431474555158548) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020088513050675347548) (lf 855780696290361366) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1368103) (lf 131955757719638) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 8486529194683838267446) (lf 7047159881) (lf 7047159881)) (node (lf 1876069) (lf 1022425979412856888) (lf 1876069) (lf 1876069)) (node (lf 3440941) (lf 7969876233336327274528) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1138699) (lf 3178857) (lf 990910677894529112) (lf 1138699)) (node (lf 8781505959783715618958) (lf 1135006070465789996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 8265123242996786741326) (lf 1712209) (lf 1712209)) (node (lf 1135039063399366860) (lf 936853185493598220) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 14161207443) (lf 837765197128482862) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 9297996778346138517550) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881943) (lf 1135039062794535012) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852564533) (lf 7674521155976508391444) (lf 7852564533) (lf 7852564533))) (node (node (lf 12684894349) (lf 1135009369000722437) (lf 12684894349) (lf 12684894349)) (node (lf 175925618933792) (lf 1080983769416679476) (lf 175925618933792) (lf 175925618933792)) (node (lf 140202833862875) (lf 1044959918186889238) (lf 140202833862875) (lf 140202833862875)) (node (lf 9408965512754617893054) (lf 8117504223624242528278) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6715398561535624495238) (lf 1135026961925505114) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13893214411) (lf 9371864826031473524794) (lf 13893214411) (lf 13893214411)) (node (lf 108203214782563297027211302) (lf 15235530940) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408183) (lf 104466222448676) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 90119) (lf 3277113) (lf 972881984123240484) (lf 90119)) (node (lf 1384489) (lf 1026943869403299936) (lf 1384489) (lf 1384489)) (node (lf 14698537163) (lf 9298086856935755857978) (lf 14698537163) (lf 14698537163)) (node (lf 9076870068535266394310) (lf 124809066823768) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13624254603) (lf 3359083) (lf 972885284402954308) (lf 13624254603)) (node (lf 3288703017) (lf 963870381587218476) (lf 3288703017) (lf 3288703017)) (node (lf 53331750395921) (lf 9371927887421373104206) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523735119) (lf 7969930265536739541004) (lf 8523735119) (lf 8523735119))) (node (node (lf 12147925139) (lf 981880385204600878) (lf 12147925139) (lf 12147925139)) (node (lf 101717107859607) (lf 9298077843139431333934) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631447) (lf 9372081023002843512934) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549861) (lf 855771900062990356) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832607381) (lf 1144016568389681159) (lf 14832607381) (lf 14832607381)) (node (lf 14161584323) (lf 1080987067951611956) (lf 14161584323) (lf 14161584323)) (node (lf 140202699612367) (lf 124807187529760) (lf 140202699612367) (lf 140202699612367)) (node (lf 2072817) (lf 6493992592248802672672) (lf 2072817) (lf 2072817)))) (node (node (node (lf 1335435) (lf 3162439) (lf 990895283926433840) (lf 1335435)) (node (lf 12416524453) (lf 131956697243748) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082829) (lf 9298167921729048674362) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175145161) (lf 138003609075782) (lf 16175145161) (lf 16175145161))) (node (node (lf 5301739535) (lf 3416479) (lf 999920076709396548) (lf 5301739535)) (node (lf 3959840787) (lf 1144026463994478636) (lf 3959840787) (lf 3959840787)) (node (lf 123709085556881) (lf 8412697199984778100822) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194289) (lf 846764700405596174) (lf 16175194289) (lf 16175194289))) (node (node (lf 1253401) (lf 837768490630152199) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 8486511175887282241582) (lf 3825639465) (lf 3825639465)) (node (lf 12691792317210438467608) (lf 1022435872064864268) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783927) (lf 936852086518841364) (lf 17114783927) (lf 17114783927))) (node (node (lf 2617548835) (lf 1135019264605519879) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 9297996782744185028662) (lf 1630279) (lf 1630279)) (node (lf 1585320401323032608) (lf 1022424878559035428) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3195149) (lf 8117360113933724549152) (lf 3195149) (lf 3195149)))) (node (node (node (lf 319495) (lf 3359063) (lf 122058408656952) (lf 319495)) (node (lf 24741897609229) (lf 1144040757645852679) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 8265105227498765598796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941731) (lf 7231763265011608305676) (lf 1941731) (lf 1941731))) (node (node (lf 5435957263) (lf 98965106622508) (lf 5435957263) (lf 5435957263)) (node (lf 11363716796102272647188) (lf 1144034160575987756) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14430134419) (lf 9372081014206750490710) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 999900281875922958) (lf 974947) (lf 974947))) (node (node (lf 12416393365) (lf 927841587722567734) (lf 12416393365) (lf 12416393365)) (node (lf 12819341499) (lf 9371765743541136310324) (lf 12819341499) (lf 12819341499)) (node (lf 122610245066955) (lf 124809469083662) (lf 122610245066955) (lf 122610245066955)) (node (lf 1007707) (lf 6789122477532624715798) (lf 1007707) (lf 1007707))) (node (node (lf 88255274378863047984037892) (lf 131955220865102) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 8265123229802647207990) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123709622460577) (lf 124807187660848) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522847) (lf 122058408460320) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1187973) (lf 3408225) (lf 120959031279708) (lf 1187973)) (node (lf 131404458762415) (lf 981880382318559276) (lf 131404458762415) (lf 131404458762415)) (node (lf 113813078204559) (lf 9371972922318135263308) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315693645) (lf 8117288045344570212364) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027202705) (lf 126452763508780) (lf 14027202705) (lf 14027202705)) (node (lf 9002857884217955877012) (lf 1080962878292787246) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308438262711091220) (lf 9298185957018279116896) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 2056403) (lf 7969930266636251168782) (lf 2056403) (lf 2056403))) (node (node (lf 1548449) (lf 918836587625283642) (lf 1548449) (lf 1548449)) (node (lf 140200551833775) (lf 8265069185507607035956) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709890977997) (lf 1022405086409916438) (lf 123709890977997) (lf 123709890977997)) (node (lf 16980353213) (lf 990895282181603350) (lf 16980353213) (lf 16980353213))) (node (node (lf 88859811084653856798556166) (lf 1144031961552699399) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 9298194941127789690934) (lf 14027399365) (lf 14027399365)) (node (lf 128108474179749) (lf 124809469427768) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408175) (lf 8117504229121800667168) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 548875) (lf 3440955) (lf 104466222465062) (lf 548875)) (node (lf 7046766631) (lf 131956428808288) (lf 7046766631) (lf 7046766631)) (node (lf 8043708269824413548682) (lf 8412679170193105797178) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870067985174806694) (lf 16846143678) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1400971) (lf 3482023) (lf 972891881472720976) (lf 1400971)) (node (lf 132503030849681) (lf 131953609588780) (lf 132503030849681) (lf 132503030849681)) (node (lf 12396644407632368042000) (lf 9298167932724164952142) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114734831) (lf 999920072951300108) (lf 17114734831) (lf 17114734831))) (node (node (lf 5838675991) (lf 1035923580733145134) (lf 5838675991) (lf 5838675991)) (node (lf 105015642742935) (lf 9298086850338686091310) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068439) (lf 1022395190134030348) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800679) (lf 7969714097152671875092) (lf 8523800679) (lf 8523800679))) (node (node (lf 19193397270) (lf 981896878013235276) (lf 19193397270) (lf 19193397270)) (node (lf 8338874188302428700867) (lf 9371972909123995729972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144037465621479638) (lf 1022425977802244128) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3162371) (lf 7674584212968361459744) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597603) (lf 3457357) (lf 990896383438061616) (lf 1597603)) (node (lf 15637881001) (lf 1144039658134208517) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301381) (lf 9371972912422530613306) (lf 121510062301381) (lf 121510062301381)) (node (lf 893027) (lf 124809469624400) (lf 893027) (lf 893027))) (node (node (lf 81605370723237347941498886) (lf 3539325) (lf 999917877820325958) (lf 81605370723237347941498886)) (node (lf 12148170899) (lf 131955220398124) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906966728) (lf 9371927891819419615318) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507057856689) (lf 7969714093854136991758) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5972893719) (lf 1035926877187244037) (lf 5972893719) (lf 5972893719)) (node (lf 12416639157) (lf 1080989266572247086) (lf 12416639157) (lf 12416639157)) (node (lf 1008925627905540248) (lf 1022399588314824718) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2023657) (lf 882809990501924884) (lf 2023657) (lf 2023657))) (node (node (lf 12013838499) (lf 1144026463994478599) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 9371864823832450269238) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101321437) (lf 1022438072698765348) (lf 15101321437) (lf 15101321437)) (node (lf 3162383) (lf 855785095008026656) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1368199) (lf 3490135) (lf 122058542874680) (lf 1368199)) (node (lf 11068532859376786292748) (lf 139654083887109) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12322920481182758551622) (lf 8265123241897275113548) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1958115) (lf 6051198665889813790732) (lf 1958115) (lf 1958115))) (node (node (lf 3288604689) (lf 112155286667271) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740181) (lf 1135030259721961516) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973368901) (lf 9371954915616207143002) (lf 5973368901) (lf 5973368901)) (node (lf 679987) (lf 891817189354029070) (lf 679987) (lf 679987))) (node (node (lf 14564139161) (lf 981884783251111990) (lf 14564139161) (lf 14564139161)) (node (lf 12819325107) (lf 9297996781644673400884) (lf 12819325107) (lf 12819325107)) (node (lf 9224371956933029675210) (lf 1022407285298987028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056411) (lf 7674566193072293806102) (lf 2056411) (lf 2056411))) (node (node (lf 125906229436579) (lf 1144027564110495822) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286983) (lf 9298140897932261146678) (lf 5973286983) (lf 5973286983)) (node (lf 827491) (lf 1022431476434206768) (lf 827491) (lf 827491)) (node (lf 3260709) (lf 936853186835775520) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1253521) (lf 3514795) (lf 990899682778251332) (lf 1253521)) (node (lf 105015105872015) (lf 1144009971319816236) (lf 105015105872015) (lf 105015105872015)) (node (lf 131406606491791) (lf 1144046260438679628) (lf 131406606491791) (lf 131406606491791)) (node (lf 7315497005) (lf 7674638245168773726220) (lf 7315497005) (lf 7315497005))) (node (node (lf 3422740499) (lf 138547391594540) (lf 3422740499) (lf 3422740499)) (node (lf 31339772796951) (lf 9297978763947629002798) (lf 31339772796951) (lf 31339772796951)) (node (lf 12618104419557713788950) (lf 9371981940512506298464) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1728691) (lf 999917874062229518) (lf 1728691) (lf 1728691))) (node (node (lf 1810581) (lf 981886982408585274) (lf 1810581) (lf 1810581)) (node (lf 139650796044462) (lf 9298086853637220974644) (lf 139650796044462) (lf 139650796044462)) (node (lf 16980353243) (lf 1022424877619511318) (lf 16980353243) (lf 16980353243)) (node (lf 1720444884832141422) (lf 122058542596118) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 100616656707747) (lf 1035947769988956250) (lf 100616656707747) (lf 100616656707747)) (node (lf 15638077641) (lf 9372080996614564446262) (lf 15638077641) (lf 15638077641)) (node (lf 8707908163813707907236) (lf 124807724630084) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244337) (lf 999920074293477408) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 122058542727206) (lf 1138821)) (node (lf 3825606697) (lf 1135030260460388448) (lf 3825606697) (lf 3825606697)) (node (lf 44535388872717) (lf 9371909862027747311674) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621353597059530792) (lf 1022435875822960708) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 9887652990688889487364) (lf 3506547) (lf 990910678028746840) (lf 9887652990688889487364)) (node (lf 131953275027600) (lf 981886979388424236) (lf 131953275027600) (lf 131953275027600)) (node (lf 123709085573321) (lf 9298185947122674466894) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040911055) (lf 999880490666328078) (lf 16040911055) (lf 16040911055))) (node (node (lf 84023517546404981246148614) (lf 131953073381422) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 9298122879135705120814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 1022407284762116108) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798647) (lf 8560027921910960783380) (lf 7986798647) (lf 7986798647))) (node (node (lf 1318945) (lf 1035940071326973957) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 1135039059573309492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 124809469231136) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 855775199403229216) (lf 3547567) (lf 3547567)))) (node (node (node (lf 303109) (lf 3457359) (lf 7969930285327948841008) (lf 303109)) (node (lf 3959808043) (lf 131956831207429) (lf 3959808043) (lf 3959808043)) (node (lf 130306155323533) (lf 1135039059975962682) (lf 130306155323533) (lf 130306155323533)) (node (lf 909411) (lf 124809469689944) (lf 909411) (lf 909411))) (node (node (lf 927820697673220230) (lf 3441023) (lf 999917878491414608) (lf 927820697673220230)) (node (lf 12550824099) (lf 1035945568885194796) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609906933904) (lf 9371954913417183887446) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175145169) (lf 8117306060842591354894) (lf 16175145169) (lf 16175145169))) (node (node (lf 3825475609) (lf 1135006071070359604) (lf 3825475609) (lf 3825475609)) (node (lf 12416622745) (lf 9298194936729743179822) (lf 12416622745) (lf 12416622745)) (node (lf 1558312547454246986) (lf 1022413881966198798) (lf 1558312547454246986) (lf 1558312547454246986)) (node (lf 2007257) (lf 990896381559013396) (lf 2007257) (lf 2007257))) (node (node (lf 8338730055520019054755) (lf 981897977390645326) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393151171) (lf 1080977172481032246) (lf 118211393151171) (lf 118211393151171)) (node (lf 123710025113761) (lf 124807187578918) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277077) (lf 999900283083882528) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598033) (lf 3359067) (lf 8117504242315940200504) (lf 598033)) (node (lf 11142328842871013457958) (lf 1144052852273938437) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 122609573945547) (lf 9298140910026889052236) (lf 122609573945547) (lf 122609573945547)) (node (lf 1859787) (lf 8117243009348296425484) (lf 1859787) (lf 1859787))) (node (node (lf 10805715087) (lf 119852807585797) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447573) (lf 1135032458745249836) (lf 103916265447573) (lf 103916265447573)) (node (lf 6241853461) (lf 9371972930014716657754) (lf 6241853461) (lf 6241853461)) (node (lf 2007267) (lf 122058542530574) (lf 2007267) (lf 2007267))) (node (node (lf 1532043) (lf 1035927978779656246) (lf 1532043) (lf 1532043)) (node (lf 12685107381) (lf 8265060178308352278580) (lf 12685107381) (lf 12685107381)) (node (lf 68725987057755) (lf 124807187431444) (lf 68725987057755) (lf 68725987057755)) (node (lf 1711436586065756268) (lf 999889287296352278) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 8412526037914533249156) (lf 1026938371845161046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 1080987068085829686) (lf 7047028805) (lf 7047028805)) (node (lf 1892579) (lf 124807187726392) (lf 1892579) (lf 1892579)) (node (lf 3309863) (lf 1044939577892864032) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646745) (lf 3506533) (lf 972891881338503248) (lf 1646745)) (node (lf 8781505959783715651750) (lf 963869282075574316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297806) (lf 1080981572138221646) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980484325) (lf 8117396131735627300876) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161191059) (lf 139647037456428) (lf 14161191059) (lf 14161191059)) (node (lf 11437512781245968597014) (lf 8043618181331607306286) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 119311441748119) (lf 1080990369707769956) (lf 119311441748119) (lf 119311441748119)) (node (lf 1024117) (lf 5903633724897170210836) (lf 1024117) (lf 1024117))) (node (node (lf 10805747853) (lf 131953878671418) (lf 10805747853) (lf 10805747853)) (node (lf 21475295264) (lf 8265123228703135580212) (lf 21475295264) (lf 21475295264)) (node (lf 1135030266232520908) (lf 1022438071759241238) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17114783967) (lf 999906879482658838) (lf 17114783967) (lf 17114783967))) (node (node (lf 127005338427555) (lf 131956025802759) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107553867) (lf 8486421110491804434490) (lf 6107553867) (lf 6107553867)) (node (lf 57731273252903) (lf 124809335242844) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473717) (lf 7231916400593078714404) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 104466222546992) (lf 1138823)) (node (lf 11879653543) (lf 1144037459715145824) (lf 11879653543) (lf 11879653543)) (node (lf 59928551661581) (lf 9298140900131284402234) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145191) (lf 1022431477910601798) (lf 16175145191) (lf 16175145191))) (node (node (lf 13758472331) (lf 3187075) (lf 8117459212916736180292) (lf 13758472331)) (node (lf 3691421747) (lf 1144016568389681196) (lf 3691421747) (lf 3691421747)) (node (lf 132505178595473) (lf 1135039061318139982) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040714415) (lf 7305586271203111387150) (lf 16040714415) (lf 16040714415))) (node (node (lf 963853893275631750) (lf 1144009971924451374) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515577) (lf 8486484154289517969454) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 124807321583628) (lf 1777753) (lf 1777753)) (node (lf 2023639) (lf 8117396136133673811988) (lf 2023639) (lf 2023639))) (node (node (lf 6509830161) (lf 131955086163975) (lf 6509830161) (lf 6509830161)) (node (lf 8412634141899923931268) (lf 8043618185729653817398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332287299617) (lf 1022413883442593828) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227913) (lf 846773497706709024) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1351813) (lf 3375445) (lf 104466222612536) (lf 1351813)) (node (lf 12550758563) (lf 1135033558861054054) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132676) (lf 1080977173957427276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811051) (lf 138003609256028) (lf 811051) (lf 811051))) (node (node (lf 1187857) (lf 113258757996549) (lf 999920078051573848) (lf 1187857)) (node (lf 31339638579221) (lf 1008926169741606956) (lf 31339638579221) (lf 31339638579221)) (node (lf 745555) (lf 1080990368768245846) (lf 745555) (lf 745555)) (node (lf 8892402629997261095088) (lf 999890386271125518) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10805780631) (lf 837769595309211702) (lf 10805780631) (lf 10805780631)) (node (lf 172631513325618) (lf 8043600170231632674868) (lf 172631513325618) (lf 172631513325618)) (node (lf 14967087323) (lf 1022425976594284558) (lf 14967087323) (lf 14967087323)) (node (lf 1777849) (lf 999913476418306068) (lf 1777849) (lf 1777849))) (node (node (lf 55528357437477) (lf 1026933973798649934) (lf 55528357437477) (lf 55528357437477)) (node (lf 7896134315035445444742) (lf 8486466144289054965814) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123709890961569) (lf 1022431475763118118) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326231) (lf 891816091050360864) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1187975) (lf 3490139) (lf 107764891746372) (lf 1187975)) (node (lf 97318524510351) (lf 810743593928343596) (lf 97318524510351) (lf 97318524510351)) (node (lf 131406606508239) (lf 1080987069562224716) (lf 131406606508239) (lf 131406606508239)) (node (lf 1663147) (lf 855771899526119436) (lf 1663147) (lf 1663147))) (node (node (lf 11879456909) (lf 123154362794028) (lf 11879456909) (lf 11879456909)) (node (lf 6936804533563976614036) (lf 138554572242988) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7852302357) (lf 1144046261378203738) (lf 7852302357) (lf 7852302357)) (node (lf 2023651) (lf 999906878945787918) (lf 2023651) (lf 2023651))) (node (node (lf 14698373259) (lf 1135007170581987382) (lf 14698373259) (lf 14698373259)) (node (lf 138551150198964) (lf 9298077846437966217268) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510321741) (lf 1022435872601735188) (lf 6510321741) (lf 6510321741)) (node (lf 1711436585663037532) (lf 999895884366217238) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 56628003282983) (lf 131955757334535) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490512069) (lf 1080989267109118006) (lf 13490512069) (lf 13490512069)) (node (lf 57731139018789) (lf 1022431476971077688) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457325) (lf 8117450185926272122912) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1006739467) (lf 3211625) (lf 122060287737944) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 1144013269854748716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 8412697195586731589710) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 990896381022142476) (lf 1957999) (lf 1957999))) (node (node (lf 1466515) (lf 837765197262700590) (lf 1466515) (lf 1466515)) (node (lf 101717107957911) (lf 9371783754641110941742) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 1144046262049292388) (lf 135804250415303) (lf 135804250415303)) (node (lf 958517) (lf 999881590580625428) (lf 958517) (lf 958517))) (node (node (lf 14832377997) (lf 1135009369605242938) (lf 14832377997) (lf 14832377997)) (node (lf 1597507) (lf 9298140896832749518900) (lf 1597507) (lf 1597507)) (node (lf 123710025162959) (lf 1022407286104293408) (lf 123710025162959) (lf 123710025162959)) (node (lf 2089213) (lf 999913476552523798) (lf 2089213) (lf 2089213))) (node (node (lf 8486285992611741450374) (lf 1144034161046044762) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980291) (lf 7896134307331279798330) (lf 13758980291) (lf 13758980291)) (node (lf 131407277777095) (lf 16846143676) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424567) (lf 936852087592583204) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155655) (lf 3309881) (lf 990896382632755236) (lf 155655)) (node (lf 2751782949) (lf 1035951066443415557) (lf 2751782949) (lf 2751782949)) (node (lf 13893197963) (lf 9371873833230728282170) (lf 13893197963) (lf 13893197963)) (node (lf 9076870068535266394278) (lf 124809335259228) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1171595) (lf 3391851) (lf 990899682912469060) (lf 1171595)) (node (lf 3288702993) (lf 981884780365135916) (lf 3288702993) (lf 3288702993)) (node (lf 101553310987325458780586000) (lf 8412724217184495861838) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735087) (lf 8117504218126684389388) (lf 8523735087) (lf 8523735087))) (node (node (lf 12147957909) (lf 981880385338818606) (lf 12147957909) (lf 12147957909)) (node (lf 135802102669463) (lf 8265069182209072152622) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 1144052859924365436) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549813) (lf 7231844334202947633172) (lf 16980549813) (lf 16980549813))) (node (node (lf 14832607373) (lf 1144016568994218042) (lf 14832607373) (lf 14832607373)) (node (lf 13624729795) (lf 9298167918430513791028) (lf 13624729795) (lf 13624729795)) (node (lf 140202699579599) (lf 124807321747488) (lf 140202699579599) (lf 140202699579599)) (node (lf 2072801) (lf 846766900636844064) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1597579) (lf 3211591) (lf 122058408591408) (lf 1597579)) (node (lf 15637749925) (lf 131956697260132) (lf 15637749925) (lf 15637749925)) (node (lf 121509793849541) (lf 9371954898024021098554) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175145129) (lf 1044959921408114758) (lf 16175145129) (lf 16175145129))) (node (node (lf 3154239499) (lf 3441021) (lf 7969930297422576746566) (lf 3154239499)) (node (lf 12282405043) (lf 963883575726948396) (lf 12282405043) (lf 12282405043)) (node (lf 132505178579089) (lf 8486484176279750525014) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507191877809) (lf 855771899660337166) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1677910037) (lf 1008905281637974068) (lf 1677910037) (lf 1677910037)) (node (lf 3825639449) (lf 1080987067548958766) (lf 3825639449) (lf 3825639449)) (node (lf 15101272279) (lf 1022438071088152588) (lf 15101272279) (lf 15101272279)) (node (lf 16577781975) (lf 972880883537870868) (lf 16577781975) (lf 16577781975))) (node (node (lf 2886000675) (lf 1135019265344110668) (lf 2886000675) (lf 2886000675)) (node (lf 56630687883331) (lf 8043699250522946633782) (lf 56630687883331) (lf 56630687883331)) (node (lf 1585320401054597152) (lf 1022425978070679588) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244301) (lf 999895885037305888) (lf 3244301) (lf 3244301)))) (node (node (node (lf 581639) (lf 3408215) (lf 936853188446388280) (lf 581639)) (node (lf 26941055082509) (lf 1144040758250029158) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 1080981572004003916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056429) (lf 7674485122781442850828) (lf 2056429) (lf 2056429))) (node (node (lf 2214731789) (lf 100064484048940) (lf 2214731789) (lf 2214731789)) (node (lf 11363716797751741415444) (lf 1026943867054456876) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14698569923) (lf 8486511200076538052698) (lf 14698569923) (lf 14698569923)) (node (lf 974931) (lf 104466222268430) (lf 974931) (lf 974931))) (node (node (lf 14563877013) (lf 927841584031383559) (lf 14563877013) (lf 14563877013)) (node (lf 103916399648939) (lf 8043618184630142189620) (lf 103916399648939) (lf 103916399648939)) (node (lf 14967070931) (lf 138003608616974) (lf 14967070931) (lf 14967070931)) (node (lf 1007675) (lf 846764700942467094) (lf 1007675) (lf 1007675))) (node (node (lf 88255274414891845003001860) (lf 1135020364721520718) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 8412697182392592056374) (lf 1646665) (lf 1646665)) (node (lf 15101272225) (lf 124807321878576) (lf 15101272225) (lf 15101272225)) (node (lf 3178789) (lf 1044938478381236256) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1253509) (lf 3440993) (lf 14899724476) (lf 1253509)) (node (lf 131403519221903) (lf 1008901980485435436) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439694991) (lf 1080990368097157196) (lf 122609439694991) (lf 122609439694991)) (node (lf 7315693613) (lf 999887087601975308) (lf 7315693613) (lf 7315693613))) (node (node (lf 7674638256168252850316) (lf 16107216940) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857885867424645268) (lf 9297969756748374245422) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 9371972933313251541088) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 8117504219226196017166) (lf 2056371) (lf 2056371))) (node (node (lf 1810593) (lf 927843786880041018) (lf 1810593) (lf 1810593)) (node (lf 105015844192430) (lf 8412643138097551884340) (lf 105015844192430) (lf 105015844192430)) (node (lf 15101305051) (lf 1022407285433204758) (lf 15101305051) (lf 15101305051)) (node (lf 9335178535360133824700) (lf 122058408378390) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88859811120682653817520134) (lf 1144031962157006934) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270277) (lf 9371981917422762115126) (lf 14564270277) (lf 14564270277)) (node (lf 130307497435301) (lf 1044959920468590648) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457327) (lf 999913477223612448) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286739) (lf 3473723) (lf 990895283255345190) (lf 286739)) (node (lf 3288670245) (lf 131956428505095) (lf 3288670245) (lf 3288670245)) (node (lf 1679437) (lf 8486466146488078221370) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 127558584090728) (lf 1908841) (lf 1908841))) (node (node (lf 1663115) (lf 3359091) (lf 990906279982235728) (lf 1663115)) (node (lf 97318457376912) (lf 1135007169977434156) (lf 97318457376912) (lf 97318457376912)) (node (lf 123709085573325) (lf 9371954909019137376334) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194319) (lf 5903624714399380570126) (lf 16175194319) (lf 16175194319))) (node (node (lf 3691175955) (lf 131953072652293) (lf 3691175955) (lf 3691175955)) (node (lf 135802505322647) (lf 8043744282121173909550) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116066455) (lf 1022398488668962828) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 8117288049742616723476) (lf 8523800663) (lf 8523800663))) (node (node (lf 19193397262) (lf 1008918475777507404) (lf 19193397262) (lf 19193397262)) (node (lf 1613893) (lf 1080990366486544436) (lf 1613893) (lf 1613893)) (node (lf 1144037465621479630) (lf 1022431475360464928) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3416479) (lf 8117306070738196004896) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 122058542809136) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1144039658604183652) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 1080990366889197626) (lf 130306155323589) (lf 130306155323589)) (node (lf 1007725) (lf 138003609157712) (lf 1007725) (lf 1007725))) (node (node (lf 113811198713999) (lf 3359103) (lf 8560262136579375169606) (lf 113811198713999)) (node (lf 12550856883) (lf 1135020364117164076) (lf 12550856883) (lf 12550856883)) (node (lf 8265082710607389065360) (lf 8486511197877514797142) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175177937) (lf 8117288046444081840142) (lf 16175177937) (lf 16175177937))) (node (node (lf 2214797333) (lf 1035926879268028468) (lf 2214797333) (lf 2214797333)) (node (lf 12416639145) (lf 9298185929530488422446) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 1022405085873045518) (lf 1794139) (lf 1794139)) (node (lf 2023641) (lf 891817189756682260) (lf 2023641) (lf 2023641))) (node (node (lf 11476983971) (lf 1144026464598868044) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 7896134305132256542774) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025179345) (lf 1044959919126413348) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178773) (lf 7674674284960909033504) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1630343) (lf 3539287) (lf 7674728341350577111096) (lf 1630343)) (node (lf 11068532857727317475340) (lf 139654083944574) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12322920481182758551566) (lf 8412697194487219961932) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2056431) (lf 7674512144379207122956) (lf 2056431) (lf 2056431))) (node (node (lf 5436088337) (lf 113258623778860) (lf 5436088337) (lf 5436088337)) (node (lf 103915996995749) (lf 1144037459110920236) (lf 103915996995749) (lf 103915996995749)) (node (lf 6241804309) (lf 8486529214475047567450) (lf 6241804309) (lf 6241804309)) (node (lf 111830139851395718072385586) (lf 936853185627815950) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7969822190145161576596) (lf 981884783385329718) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819325099) (lf 9371783757939645825076) (lf 12819325099) (lf 12819325099)) (node (lf 1810525) (lf 1022408384810631188) (lf 1810525) (lf 1810525)) (node (lf 2056379) (lf 8117288050842128351254) (lf 2056379) (lf 2056379))) (node (node (lf 125906229469349) (lf 981902375571374166) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047028807) (lf 9371927874227233570870) (lf 7047028807) (lf 7047028807)) (node (lf 843875) (lf 1022438073504071728) (lf 843875) (lf 843875)) (node (lf 3309861) (lf 972881983854805024) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384593) (lf 3375461) (lf 122058945560644) (lf 1384593)) (node (lf 131403384938639) (lf 819754091852234796) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297862) (lf 9372081008709192351820) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177957) (lf 8117360102938608271372) (lf 16175177957) (lf 16175177957))) (node (node (lf 10134659219) (lf 138546786959367) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 7527109347266800336942) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419007622332438) (lf 1135039062526099552) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9224480056518695862450) (lf 999920073085517838) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1548429) (lf 1008908580172857402) (lf 1548429) (lf 1548429)) (node (lf 139650796011694) (lf 1080981570393391156) (lf 139650796011694) (lf 139650796011694)) (node (lf 15101305037) (lf 1022425977131155478) (lf 15101305037) (lf 15101305037)) (node (lf 210015244730486) (lf 1044939577221775382) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 100617059377319) (lf 1035947770123173978) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 7600977394952135344186) (lf 1663051) (lf 1663051)) (node (lf 9003056068993060733092) (lf 124807858847814) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309873) (lf 8560280130087163756576) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 999907980068044838) (lf 1204357)) (node (lf 7046832169) (lf 1144037459110920197) (lf 7046832169) (lf 7046832169)) (node (lf 51132727140365) (lf 8265123232001670463546) (lf 51132727140365) (lf 51132727140365)) (node (lf 1621353596925313064) (lf 1022438074846249028) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 9887797105876965343236) (lf 3539315) (lf 122060287754328) (lf 9887797105876965343236)) (node (lf 1080961229026295952) (lf 1008908577555300396) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132505178595529) (lf 9371972923417646891086) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040911023) (lf 5903633721598635327502) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782161559) (lf 1135002772535476270) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 9371909855430677545006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 1022413881831981068) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 855780696156143636) (lf 7986667575) (lf 7986667575))) (node (node (lf 270361) (lf 1035940073407561804) (lf 270361) (lf 270361)) (node (lf 125907840311491) (lf 1144046258828066868) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332555800657) (lf 138003608764448) (lf 53332555800657) (lf 53332555800657)) (node (lf 3383707) (lf 8117315077937450762272) (lf 3383707) (lf 3383707)))) (node (node (node (lf 565253) (lf 3490127) (lf 8117504237917893689392) (lf 565253)) (node (lf 11745452195) (lf 131956831461478) (lf 11745452195) (lf 11745452195)) (node (lf 121509793800333) (lf 1144046259230720058) (lf 121509793800333) (lf 121509793800333)) (node (lf 909387) (lf 138003609223256) (lf 909387) (lf 909387))) (node (node (lf 7600842263877932630150) (lf 3473791) (lf 8560262142076933308496) (lf 7600842263877932630150)) (node (lf 12550824083) (lf 131955757334572) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609772716176) (lf 1080989269256601686) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175145137) (lf 999889286759481358) (lf 16175145137) (lf 16175145137))) (node (node (lf 5972959257) (lf 1135006071204577332) (lf 5972959257) (lf 5972959257)) (node (lf 833265998702641304) (lf 1135039059170656302) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12765696388745191374922) (lf 1022418280012775438) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2007225) (lf 122058542579732) (lf 2007225) (lf 2007225))) (node (node (lf 1351717) (lf 981897977524863054) (lf 1351717) (lf 1351717)) (node (lf 127007486173379) (lf 9298086854736732602422) (lf 127007486173379) (lf 127007486173379)) (node (lf 15101321377) (lf 124807321796646) (lf 15101321377) (lf 15101321377)) (node (lf 3162391) (lf 8560118000500578123808) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598041) (lf 3391835) (lf 999913478834225208) (lf 598041)) (node (lf 11142328842871013457934) (lf 1144052852743716988) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 114912858300559) (lf 9371927886321861476428) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859755) (lf 999881590043754508) (lf 1859755) (lf 1859755))) (node (node (lf 11879456911) (lf 119855693643820) (lf 11879456911) (lf 11879456911)) (node (lf 101716973625493) (lf 1144039658134208556) (lf 101716973625493) (lf 101716973625493)) (node (lf 7852466245) (lf 1080990369036681306) (lf 7852466245) (lf 7852466245)) (node (lf 2007251) (lf 1044939576684904462) (lf 2007251) (lf 2007251))) (node (node (lf 1794187) (lf 1035927978913873974) (lf 1794187) (lf 1794187)) (node (lf 139100906021045) (lf 8412634130898297126964) (lf 139100906021045) (lf 139100906021045)) (node (lf 6241869901) (lf 124807321649172) (lf 6241869901) (lf 6241869901)) (node (lf 1711436586065756252) (lf 6494001593950499291158) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1026919682161262724) (lf 1035945571099918422) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5973352521) (lf 9298167919530025418806) (lf 5973352521) (lf 5973352521)) (node (lf 1859779) (lf 124807321944120) (lf 1859779) (lf 1859779)) (node (lf 3326247) (lf 7305793446681575456800) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1646761) (lf 3424615) (lf 990906279848018000) (lf 1646761)) (node (lf 8781442908838841073806) (lf 1008905279020367916) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125265038) (lf 9298122896727891165262) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906676941) (lf 104466222252044) (lf 15906676941) (lf 15906676941))) (node (node (lf 1237139) (lf 810743599364210734) (lf 1237139) (lf 1237139)) (node (lf 11437512780695877238806) (lf 8264979110216524578862) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610110881991) (lf 9298194966416557129828) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566517) (lf 6789077440436839301140) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684894357) (lf 131953878056967) (lf 12684894357) (lf 12684894357)) (node (lf 21475229728) (lf 8412697181293080428596) (lf 21475229728) (lf 21475229728)) (node (lf 123710025195735) (lf 124809469149206) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114718431) (lf 8117459187627968741398) (lf 17114718431) (lf 17114718431))) (node (node (lf 127005875298467) (lf 131956026171482) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107521091) (lf 1080976073237823546) (lf 6107521091) (lf 6107521091)) (node (lf 108203214782563847118798918) (lf 138003474776156) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506485) (lf 7231952429390097743908) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 891816092124102704) (lf 1204359)) (node (lf 12416524455) (lf 1035953265466703877) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114947140) (lf 9371927876426256826426) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404841) (lf 1022435875957178438) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13758505101) (lf 3219847) (lf 999907982081310788) (lf 13758505101)) (node (lf 3959857203) (lf 1008918473160097836) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556937) (lf 1144046260572897358) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194345) (lf 8117243010447808053262) (lf 16175194345) (lf 16175194345))) (node (node (lf 7896026202252887867526) (lf 819754097153851444) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825655861) (lf 1080983769014026286) (lf 3825655861) (lf 3825655861)) (node (lf 6510288983) (lf 1022424876948422668) (lf 6510288983) (lf 6510288983)) (node (lf 2023607) (lf 8560117993903508357140) (lf 2023607) (lf 2023607))) (node (node (lf 15100813465) (lf 131955086647372) (lf 15100813465) (lf 15100813465)) (node (lf 1026930679425286276) (lf 8264979114614571089974) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1585320401323098192) (lf 1022418281489170468) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260681) (lf 855780696961450016) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1613957) (lf 3424597) (lf 936852088934760504) (lf 1613957)) (node (lf 12550758539) (lf 1135033558995271782) (lf 12550758539) (lf 12550758539)) (node (lf 8117504253868195217548) (lf 9298086866831360507980) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 614443) (lf 1044959922884509788) (lf 614443) (lf 614443))) (node (node (lf 1140973581) (lf 126452897726469) (lf 1044957173837004888) (lf 1140973581)) (node (lf 31339638464533) (lf 1035947767908483116) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107619411) (lf 9298194958719975735382) (lf 6107619411) (lf 6107619411)) (node (lf 974965) (lf 846773496498749454) (lf 974965) (lf 974965))) (node (node (lf 12416393367) (lf 918834388467810358) (lf 12416393367) (lf 12416393367)) (node (lf 172631513325610) (lf 8264961099116549947444) (lf 172631513325610) (lf 172631513325610)) (node (lf 121510733439179) (lf 936826794463068174) (lf 121510733439179) (lf 121510733439179)) (node (lf 1108019664322756792) (lf 999920073488171028) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 55528894308389) (lf 1035941170838618117) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486430125394151096454) (lf 1080981570527608886) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15101305041) (lf 1022435873809694758) (lf 15101305041) (lf 15101305041)) (node (lf 3359007) (lf 936852087324147744) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1253511) (lf 3539291) (lf 108864403374150) (lf 1253511)) (node (lf 105015240155303) (lf 837765192095219756) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609573945487) (lf 9298167931624653324364) (lf 122609573945487) (lf 122609573945487)) (node (lf 9224444023323630321834) (lf 7231844329804901122060) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14026940557) (lf 125353251864620) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 139654083887148) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262711205956) (lf 9372081016405773746266) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 2023635) (lf 7674737325460087685134) (lf 2023635) (lf 2023635))) (node (node (lf 119859250872458) (lf 1135007170716205110) (lf 119859250872458) (lf 119859250872458)) (node (lf 105015911309487) (lf 9371864822732938641460) (lf 105015911309487) (lf 105015911309487)) (node (lf 8389402717) (lf 1022438071625023508) (lf 8389402717) (lf 8389402717)) (node (lf 16980549869) (lf 855785094336938006) (lf 16980549869) (lf 16980549869))) (node (node (lf 56628003266595) (lf 131955757736022) (lf 56628003266595) (lf 56628003266595)) (node (lf 14027399367) (lf 9298185933928534933558) (lf 14027399367) (lf 14027399367)) (node (lf 107598678076773038304280644) (lf 1022435875017654328) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506477) (lf 999906880153747488) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9597722763) (lf 3228009) (lf 122060556173404) (lf 9597722763)) (node (lf 1450033) (lf 837769590141796396) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 8486484171881704013902) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523735143) (lf 8117450174931155845132) (lf 8523735143) (lf 8523735143))) (node (node (lf 1728659) (lf 918829990421299246) (lf 1728659) (lf 1728659)) (node (lf 105015777091751) (lf 8043699246124900122670) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 9372081021903331885156) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072821) (lf 6493974571253223391252) (lf 2072821) (lf 2072821))) (node (node (lf 14832607393) (lf 1135009369739460666) (lf 14832607393) (lf 14832607393)) (node (lf 4765294659) (lf 9371927873127721943092) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862863) (lf 1022408385615937568) (lf 140202833862863) (lf 140202833862863)) (node (lf 2089201) (lf 999917874599100438) (lf 2089201) (lf 2089201))) (node (node (lf 8486322021408760414342) (lf 1144034161180262490) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698520779) (lf 8265069188806141919290) (lf 14698520779) (lf 14698520779)) (node (lf 128108608413863) (lf 127558584074344) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506487) (lf 990895283121127460) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 155659) (lf 3359035) (lf 8560280132286187012132) (lf 155659)) (node (lf 3288670247) (lf 1035951068658057312) (lf 3288670247) (lf 3288670247)) (node (lf 14698504387) (lf 8043744288718243676218) (lf 14698504387) (lf 14698504387)) (node (lf 8781695141208057757862) (lf 14899724387) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11476787339) (lf 3457387) (lf 122058945577028) (lf 11476787339)) (node (lf 11215841098488869093392) (lf 1008906378532012076) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396576851988690042896) (lf 8486511193479468286030) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7449731119) (lf 999913475881435148) (lf 7449731119) (lf 7449731119))) (node (node (lf 810731505810817156) (lf 1008901983103090734) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642841255) (lf 8486430111093989425198) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804653068487) (lf 15235252347) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443547829) (lf 7305631310497920057364) (lf 16443547829) (lf 16443547829))) (node (node (lf 990895282853150860) (lf 927853682484691020) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 14161600707) (lf 9371954894725486215220) (lf 14161600707) (lf 14161600707)) (node (lf 9371954918371161194702) (lf 138001461280800) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1974497) (lf 855774099891585056) (lf 1974497) (lf 1974497)))) (node (node (node (lf 1335443) (lf 3342663) (lf 936853187909517360) (lf 1335443)) (node (lf 12416589993) (lf 1135032459349426276) (lf 12416589993) (lf 12416589993)) (node (lf 112713566560397) (lf 1080989267377553466) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855486620552901755048) (lf 1022435876628267088) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5301723147) (lf 3473789) (lf 8560226107782356140102) (lf 5301723147)) (node (lf 12550840499) (lf 1008919572671741996) (lf 12550840499) (lf 12550840499)) (node (lf 132506252353737) (lf 1080983771698380886) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177961) (lf 7231844330904412749838) (lf 16175177961) (lf 16175177961))) (node (node (lf 2214797335) (lf 1026919680013271092) (lf 2214797335) (lf 2214797335)) (node (lf 11511025036863824265240) (lf 9298167915131978907694) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384969) (lf 124809469067276) (lf 14564384969) (lf 14564384969)) (node (lf 16577781943) (lf 990895282047385620) (lf 16577781943) (lf 16577781943))) (node (node (lf 11208532131) (lf 1144026463994478597) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 1080976072969388086) (lf 56630687948871) (lf 56630687948871)) (node (lf 12986944727638820388896) (lf 1022431475628900388) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3260685) (lf 8560081971703559094304) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1171591) (lf 3424599) (lf 972881985465417784) (lf 1171591)) (node (lf 59926672416781) (lf 138554572316796) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695823) (lf 9298122895628379537484) (lf 1695823) (lf 1695823)) (node (lf 1941707) (lf 999877191997177868) (lf 1941707) (lf 1941707))) (node (node (lf 3288473613) (lf 102263507337260) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447603) (lf 1035951066443415596) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698569875) (lf 1080987070501748826) (lf 14698569875) (lf 14698569875)) (node (lf 974899) (lf 990895281644732430) (lf 974899) (lf 974899))) (node (node (lf 12416458905) (lf 927841587856785462) (lf 12416458905) (lf 12416458905)) (node (lf 12685107379) (lf 8412553066105004310580) (lf 12685107379) (lf 12685107379)) (node (lf 14967070923) (lf 1044959917650018318) (lf 14967070923) (lf 14967070923)) (node (lf 2072827) (lf 855771900197208086) (lf 2072827) (lf 2072827))) (node (node (lf 88255274414894044227608580) (lf 1135020364855738446) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4899528773) (lf 8486484158687564480566) (lf 4899528773) (lf 4899528773)) (node (lf 15101206689) (lf 1022424879364341808) (lf 15101206689) (lf 15101206689)) (node (lf 3195173) (lf 882809991307231264) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384581) (lf 3473761) (lf 127556101046376) (lf 1384581)) (node (lf 96218744414351) (lf 131953072652332) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439662223) (lf 9298194953222417596492) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389501005) (lf 6493992581253686394892) (lf 8389501005) (lf 8389501005))) (node (node (lf 1204243) (lf 16106487815) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 9371756733043346669614) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 1080990369439334496) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 999913476015652878) (lf 1859795) (lf 1859795))) (node (node (lf 1220749) (lf 963872583899070522) (lf 1220749) (lf 1220749)) (node (lf 1144019321196298414) (lf 8486430114392524308532) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 139103053766861) (lf 1022408384944848918) (lf 139103053766861) (lf 139103053766861)) (node (lf 2089087) (lf 936853186164686870) (lf 2089087) (lf 2089087))) (node (node (lf 88859811120685952352403462) (lf 1008926172358901850) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638012101) (lf 1135039059707527222) (lf 15638012101) (lf 15638012101)) (node (lf 9003074085041039229124) (lf 15235268796) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3506479) (lf 8117540257918819696672) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 548899) (lf 3506491) (lf 936853187238428710) (lf 548899)) (node (lf 3825541157) (lf 131956428824672) (lf 3825541157) (lf 3825541157)) (node (lf 42336231399437) (lf 1080981570796044346) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273498697) (lf 1022425980218163268) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1155085) (lf 3391859) (lf 122059750883408) (lf 1155085)) (node (lf 131953275027624) (lf 1144014369366392876) (lf 131953275027624) (lf 131953275027624)) (node (lf 132505178595533) (lf 8486529207877977800782) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194287) (lf 855765302590472206) (lf 16175194287) (lf 16175194287))) (node (node (lf 5838659603) (lf 131953073365038) (lf 5838659603) (lf 5838659603)) (node (lf 7010591510958326464662) (lf 8265105211006091182126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 1022399588180606988) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800631) (lf 999887088138846228) (lf 8523800631) (lf 8523800631))) (node (node (lf 157232310435854) (lf 1026932874152804428) (lf 157232310435854) (lf 157232310435854)) (node (lf 6778593349) (lf 9298194940028278063156) (lf 6778593349) (lf 6778593349)) (node (lf 1144037465621446862) (lf 1022435873407041568) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3482023) (lf 999889287967440928) (lf 3482023) (lf 3482023)))) (node (node (node (lf 106501) (lf 3359055) (lf 7674728336952530599984) (lf 106501)) (node (lf 3154485291) (lf 1144039658134208519) (lf 3154485291) (lf 3154485291)) (node (lf 114912724033677) (lf 9298194943326812946490) (lf 114912724033677) (lf 114912724033677)) (node (lf 893003) (lf 1044959922079203408) (lf 893003) (lf 893003))) (node (node (lf 113811198697611) (lf 3383707) (lf 999920076843614278) (lf 113811198697611)) (node (lf 12282388643) (lf 1008923970718318636) (lf 12282388643) (lf 12282388643)) (node (lf 8855378520966094717072) (lf 1080987070233313366) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175177905) (lf 999887087736193038) (lf 16175177905) (lf 16175177905))) (node (node (lf 3825410069) (lf 131953476018228) (lf 3825410069) (lf 3825410069)) (node (lf 12416639129) (lf 9371972905825460846638) (lf 12416639129) (lf 12416639129)) (node (lf 12765696388745191374922) (lf 1022407284896333838) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2023609) (lf 936853186030469140) (lf 2023609) (lf 2023609))) (node (node (lf 12013854883) (lf 963883578881130574) (lf 12013854883) (lf 12013854883)) (node (lf 118211393167559) (lf 8043708257722201391158) (lf 118211393167559) (lf 118211393167559)) (node (lf 15101321433) (lf 1022413883576811558) (lf 15101321433) (lf 15101321433)) (node (lf 3195157) (lf 7969822190140798730272) (lf 3195157) (lf 3195157)))) (node (node (node (lf 139269) (lf 3277145) (lf 8117450199120411656248) (lf 139269)) (node (lf 1433647) (lf 139654083887111) (lf 1433647) (lf 1433647)) (node (lf 12322920480632667160590) (lf 8486484170782192386124) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1958091) (lf 7231799293808627335180) (lf 1958091) (lf 1958091))) (node (node (lf 5436219409) (lf 113258757996588) (lf 5436219409) (lf 5436219409)) (node (lf 99517816152213) (lf 1035953265466703916) (lf 99517816152213) (lf 99517816152213)) (node (lf 5570600981) (lf 1080989269525037146) (lf 5570600981) (lf 5570600981)) (node (lf 2023669) (lf 972881982646845454) (lf 2023669) (lf 2023669))) (node (node (lf 1532051) (lf 1008906381149601846) (lf 1532051) (lf 1532051)) (node (lf 12550824107) (lf 7600977391653600460852) (lf 12550824107) (lf 12550824107)) (node (lf 6510321755) (lf 1022413882368851988) (lf 6510321755) (lf 6510321755)) (node (lf 2072701) (lf 999887088273063958) (lf 2072701) (lf 2072701))) (node (node (lf 810740302977712260) (lf 1008923973335646294) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436416069) (lf 8412724203990356328502) (lf 5436416069) (lf 5436416069)) (node (lf 811043) (lf 124809469362224) (lf 811043) (lf 811043)) (node (lf 3162407) (lf 990896382364319776) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646737) (lf 3424613) (lf 990900782289879110) (lf 1646737)) (node (lf 131404458745999) (lf 837768490630152236) (lf 131404458745999) (lf 131404458745999)) (node (lf 8191291231262545068174) (lf 8265105228598277226574) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980517101) (lf 7231952416195958210572) (lf 16980517101) (lf 16980517101))) (node (node (lf 1220755) (lf 138547525812268) (lf 1220755) (lf 1220755)) (node (lf 11437512781245968695334) (lf 7600896323561772761134) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 122610110882003) (lf 1144046261780856928) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007157) (lf 8560280120191559106574) (lf 2007157) (lf 2007157))) (node (node (lf 1810573) (lf 1026922978682372154) (lf 1810573) (lf 1810573)) (node (lf 3825606689) (lf 9298122882434240004148) (lf 3825606689) (lf 3825606689)) (node (lf 16980386013) (lf 1022431474689376278) (lf 16980386013) (lf 16980386013)) (node (lf 210015244730478) (lf 7674728322658879438870) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 127005875314855) (lf 131956025802757) (lf 127005875314855) (lf 127005875314855)) (node (lf 5302231115) (lf 7896125300132025040954) (lf 5302231115) (lf 5302231115)) (node (lf 9003074083391570215076) (lf 124808529936464) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375413) (lf 1044957170078908448) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 999913477626265638) (lf 1335429)) (node (lf 7046897705) (lf 1144037459580928096) (lf 7046897705) (lf 7046897705)) (node (lf 59929625468997) (lf 8486484160886587736122) (lf 59929625468997) (lf 59929625468997)) (node (lf 132506789404901) (lf 124809469526084) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 122060556189788) (lf 81000834017446539126980612)) (node (lf 131953274978448) (lf 131953878057004) (lf 131953274978448) (lf 131953274978448)) (node (lf 132506252353743) (lf 1080990368231374926) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718415) (lf 846759202847375374) (lf 17114718415) (lf 17114718415))) (node (node (lf 118209782145171) (lf 1135002772669693998) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 8265123225404600696878) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 1022418279878557708) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089207) (lf 855785094202720276) (lf 2089207) (lf 2089207))) (node (node (lf 794657) (lf 1035940073541779532) (lf 794657) (lf 794657)) (node (lf 125907840344261) (lf 9372080995515052818484) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332555800609) (lf 1044959918857977888) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178761) (lf 999890387479085088) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1155205) (lf 3244369) (lf 8117540266714912718896) (lf 1155205)) (node (lf 12550791339) (lf 131956831477862) (lf 12550791339) (lf 12550791339)) (node (lf 130305886822541) (lf 9372080998813587701818) (lf 130305886822541) (lf 130305886822541)) (node (lf 909355) (lf 1044959922616074328) (lf 909355) (lf 909355))) (node (node (lf 927837190414786694) (lf 3506559) (lf 999920077514702928) (lf 927837190414786694)) (node (lf 6863008549520194945170) (lf 1135024762163740716) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728595) (lf 9298185951520720978006) (lf 1728595) (lf 1728595)) (node (lf 132506789224625) (lf 7674593210272011567118) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5973155865) (lf 1144013270325116980) (lf 5973155865) (lf 5973155865)) (node (lf 1531963) (lf 1144046258425413678) (lf 1531963) (lf 1531963)) (node (lf 1558312547387064394) (lf 124807187382286) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1908953) (lf 8117450179329202356244) (lf 1908953) (lf 1908953))) (node (node (lf 55528357404707) (lf 1008919575289135182) (lf 55528357404707) (lf 55528357404707)) (node (lf 127008023044291) (lf 9371873831031705026614) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709890961617) (lf 1022424878693253158) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277079) (lf 104466222415904) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598057) (lf 3440987) (lf 999920075904090168) (lf 598057)) (node (lf 11142328842320922066958) (lf 1144052852273938439) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 122609573945543) (lf 8412724216084984234060) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056395) (lf 6493974566855176880140) (lf 2056395) (lf 2056395))) (node (node (lf 14026940559) (lf 119852807585799) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025317) (lf 131956831207468) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973254165) (lf 9298194960918998990938) (lf 5973254165) (lf 5973254165)) (node (lf 2007219) (lf 7674728318260832927758) (lf 2007219) (lf 2007219))) (node (node (lf 1794235) (lf 131953610235958) (lf 1794235) (lf 1794235)) (node (lf 16980091067) (lf 8486421107193269551156) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 1022424877485293588) (lf 8389369947) (lf 8389369947)) (node (lf 1711436586065690716) (lf 999890386807996438) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1026919682362613892) (lf 131955757334533) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7047094345) (lf 9371954895824997842998) (lf 7047094345) (lf 7047094345)) (node (lf 1859747) (lf 1022424879901212728) (lf 1859747) (lf 1859747)) (node (lf 3375405) (lf 7674728328156437577760) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7379454317793767374980) (lf 3457383) (lf 122059750867024) (lf 7379454317793767374980)) (node (lf 8781505959783715651726) (lf 131953475354668) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092016033906830) (lf 9371909873022863589454) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484301) (lf 122058408296460) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013723795) (lf 819750798618968110) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091763) (lf 1080966176827719726) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804653084887) (lf 9371981942711529554020) (lf 135804653084887) (lf 135804653084887)) (node (lf 958565) (lf 855766402504769556) (lf 958565) (lf 958565))) (node (node (lf 14832378005) (lf 131953878687802) (lf 14832378005) (lf 14832378005)) (node (lf 175925618933792) (lf 8486484157588052852788) (lf 175925618933792) (lf 175925618933792)) (node (lf 123710025195727) (lf 138003608682518) (lf 123710025195727) (lf 123710025195727)) (node (lf 17114587327) (lf 999907978994302998) (lf 17114587327) (lf 17114587327))) (node (node (lf 127005875364007) (lf 1135026961791287386) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107521035) (lf 9298077849736501100602) (lf 6107521035) (lf 6107521035)) (node (lf 108203214782563847118798886) (lf 14899708003) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522869) (lf 8117396144929766834212) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 936852088397889584) (lf 1335431)) (node (lf 15637749927) (lf 1035953267547095140) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939107644646129676) (lf 8486511182484352008250) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257865) (lf 1022438074980466758) (lf 15638257865) (lf 15638257865))) (node (node (lf 918813498284261508) (lf 3375485) (lf 8117504248913009967172) (lf 918813498284261508)) (node (lf 3959873587) (lf 131955086164012) (lf 3959873587) (lf 3959873587)) (node (lf 132505178579145) (lf 9372081009808703979598) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074449) (lf 999881590177972238) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 963870386017198214) (lf 819754097288069172) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 3825655849) (lf 9298140893534214635566) (lf 3825655849) (lf 3825655849)) (node (lf 6510288969) (lf 1022425976460066828) (lf 6510288969) (lf 6510288969)) (node (lf 17114783975) (lf 104466222317588) (lf 17114783975) (lf 17114783975))) (node (node (lf 15100813457) (lf 1135019264605519877) (lf 15100813457) (lf 15100813457)) (node (lf 1026932878448541828) (lf 8412553067204515938358) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 12986944727638820388896) (lf 124807187562532) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3293449) (lf 7674638256163890004000) (lf 3293449) (lf 3293449)))) (node (node (node (lf 122887) (lf 3473749) (lf 972880885953790008) (lf 122887)) (node (lf 837765199679471754) (lf 1144040757645852677) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8707800064226900869260) (lf 9371873843126332932172) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 109412288176133264657432618) (lf 5903597691702104670220) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214731791) (lf 95666437472300) (lf 2214731791) (lf 2214731791)) (node (lf 11363716797751741530148) (lf 131956025802796) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14698602707) (lf 1135039061855010902) (lf 14698602707) (lf 14698602707)) (node (lf 958547) (lf 855780695753490446) (lf 958547) (lf 958547))) (node (node (lf 14563877015) (lf 918834388602028086) (lf 14563877015) (lf 14563877015)) (node (lf 1414197357163462698) (lf 1080963978207084596) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 14832853203) (lf 1022431474152505358) (lf 14832853203) (lf 14832853203)) (node (lf 1024123) (lf 6051252714582900473878) (lf 1024123) (lf 1024123))) (node (node (lf 55528894341157) (lf 1035941173053407310) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 9298122883533751631926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101304993) (lf 1044959919260631078) (lf 15101304993) (lf 15101304993)) (node (lf 3408159) (lf 972880884343177248) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1384583) (lf 3318163) (lf 114361961513040) (lf 1384583)) (node (lf 97318524477583) (lf 918829986595848236) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967695) (lf 9371954907919625748556) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941613) (lf 7674566187574735667212) (lf 1941613) (lf 1941613))) (node (node (lf 11879587985) (lf 125351036813319) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759956) (lf 1144052852273938476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262711205908) (lf 8486529217773582450784) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 2023603) (lf 8117459183229922230286) (lf 2023603) (lf 2023603))) (node (node (lf 1319061) (lf 1144014369836744758) (lf 1319061) (lf 1319061)) (node (lf 140200551866551) (lf 7896134304032744914996) (lf 140200551866551) (lf 140200551866551)) (node (lf 68725987057741) (lf 124809469132820) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980549853) (lf 999900282412793878) (lf 16980549853) (lf 16980549853))) (node (node (lf 56628540203047) (lf 1135024762768031830) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270279) (lf 9371972910223507357750) (lf 14564270279) (lf 14564270279)) (node (lf 107598678076773038304280612) (lf 1022438074040942648) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522861) (lf 8117459193125526880288) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1155211) (lf 3309929) (lf 1044956072446328924) (lf 1155211)) (node (lf 3288719405) (lf 918834384642424876) (lf 3288719405) (lf 3288719405)) (node (lf 53331750412305) (lf 1080983771161509966) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449927759) (lf 999906878811570188) (lf 7449927759) (lf 7449927759))) (node (node (lf 1220629) (lf 927837189676056622) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 8265060175009817395246) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415255) (lf 1135039062928752742) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007269) (lf 6789122476433113088020) (lf 2007269) (lf 2007269))) (node (node (lf 12684796045) (lf 1144016568389681157) (lf 12684796045) (lf 12684796045)) (node (lf 13356277955) (lf 8412724202890844700724) (lf 13356277955) (lf 13356277955)) (node (lf 122610245099727) (lf 1022413883174158368) (lf 122610245099727) (lf 122610245099727)) (node (lf 2089185) (lf 999920073622388758) (lf 2089185) (lf 2089185))) (node (node (lf 8486322024707362447494) (lf 1026943869269082208) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13758980235) (lf 8486430117691059191866) (lf 13758980235) (lf 13758980235)) (node (lf 131407143297191) (lf 124807724646468) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522871) (lf 122058408493092) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p35021 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4676201919ca37f0e9c77051bd8e7e1c343b651bb89a642523c6c78d114146e62508440a36f08dc32e51b5a30619728cdd19b108d46ce3a6823706c21a641a886df0ef146c640a8374a35f22bc429517d8e8614cc298863522f91dbe3a0876ea35b065c2d151ab87723ed28d4c6830edd1d5e39f866904fe1d5c1ba91a79142228c40b482fa21a20ba8d2c1111ed521a639f88ad11621e543c6889f10aa44aa3c8c79110d1468e07a8120a34314742754293a2ca1f82147c29300da0a3a28bc6670ea1144628b86dd0a21467e3429124a33b1a3432e519b913222ca8ccc405080200b23a8c7410ea2465e3f491958e821c2c33e876a8bf317342fc51938ba61a4c1dc87250c151d6e379875aa323087c10c85e8a31f174c2eb81fa91071e54441863e90b71e4442d51738e9a45ca8c6c6670ab2462e3a091890ea2227c3ca8853115a2f828c4c3f30d061d0435e86bf0ed212c42975187914621528c2c08d02b2101c016518387fe0fec01651818ed212c62588854a2ff02341c480fd005921d643a88b2a2fb1b143b4517b8baa175c01651798e1a1da28bbc8a71057222c415517589761554297517386ae1d928b8c6750cb945be2e887030ce617a28b6c0a108e11fa68b288ac8f271e4c3f4478f8e821e3a43ac89910e92216442863e8fcb0e9c2fc478f845e1dc445a878f0fca09fc1294341853e0d028b5c13f023145a625c84e88ed31d043b4516790a64596457889ea2c7222c3f251618e8208cc12b877122bf1f9444588b4a2bb07e434a81fca2b703b4083515980b2200c3cec8890f39455e15886ed01f20c4a8aac37f07790b9601d8219034e074a16dc2db0dae0b92079c0f301e21bb28a9c2a706a1454608c87290235431e15283129f6b1c9c8634fa78dbe1bac28744f789de13dc3764f999f6a3e6410b8fa69f6b084c10a8fb4a29f1514264514d8072050c03b51398bfa0f8489c514b8ba617fc32e5149834e07428a3c70105bd45167e483cd1fa54316862914307820efc22b837f0875450e1ed83dd0875431623090c4a273012c89c5141842a08447c1513f86ca1a641b4513d82ce05b4780513b87fa197289cc1fd00560efa283c5070a021bb289bc3dd08ae12ca7d2c7771f4944d62e987490e3e1bb2899c70105c544c60af816305c544be0b9817905c51f1e44e87c6800708640014823828e0682001c04b034e07f2000c00b0006000402c83a90f2e202644d8822893b127403b47bf9012228c3df512d8e7e201c40787950f22227c42d912b8a6214cc35f862f0eb144a6054818ca24f1b2c29a51258e821c3c3b85123a23e1d64890c89f0f2a201c44683390c761b3288fc62b0c621b3419c911d9122226440550e78e9615dc873511b80d614aa88cc3a3222f12e428e84e8a22b1a6c23b5113915e201a888c741053e1c3c1a090fb0ed5443e883859ca21b22bc43044b18f1a22c2255c4ab00de12c2885d05b1cea104c82f510988f6168a882c7410d0a08cc3b790fb067943be2e586f90cca43ba879c31d06e5433615382e289c7172c2ad86630722138c15e85e09a0314742ce4c978ba2179a632c7290dd92f863a0868307e61da4362852e971b325c6808b8d19fe319442d8791101e2f82632cd01192e433466a8b8d19fe1bf43a3874121e631943b250f389764412632cd01192e433466a8b8d19fe1d0433b8c6507e2154429950cd971a33fc37e87472199434e13f90d191720dd440ec793103943362b587650c8e43325f0c8b71a021d1c3a090d30eda1dbc59886c70c6e0d0461690d117c243ca883d0d710c12f863a08be0a20b15342b5857119aa31941f8852e997704440c54b8d8e822e3465d8c2ca2071d5c3188338a2030e5401650ff8e9612fc2bf90e78806152a5c6c741171a439c44f8795115a2f863b6876f0e1e1a145f0835d1661439e3a090e6a1e31bd43348752971b1d045c6823716622b5c342876f115a1e5444f90f121a92e363a6874106a20a9c8688b8d115a1bd43ca889f0eaa43c62a990f0992f340464b87470e9a33fc87b8c2c992f34043a08c97185a43fc3ca889f06ae33fc873c55d21ce1d5a87fc8ad10a6340464b8c2d0e821db43b786c50c6a14dc8784c978e82325c67f8cbba1fe227c3ca8cbaa1ff1d0487e88b10f1a202487f86c1067208c456b50ff8aba1d5287ec74121f943de3a090f70f2a227c87588090f1a22c487ec76d0ede1af43148752a1d70cec36090eaa1f722c487cc8a3101143de3a08cbb900e22b419d86c70ed9325e3a090f71012203c3c687911162216c3a0876d0ede1b1438686350d0632ec64b853719aa12fc201857f0ad6152a87bc35915ae2e3411890f5853a0ce2879c23706a143c60ab8cd4a1df06fc2f050ed88f61672875c33d0c621d4a874c74110a621543ca878d113e22c43a886290ed1439e3348ad6a1cb1d04342822f0ed6438e31f88b1110b228c44250e18e8612ec2ab852ea1bf0dfc1ed86ff073943763a1833ca1b709fc34283710ed6436640a90d7915e22b286ac6690ead434e342876ea1a30ab45f090cf8e1e1db2866d0cd02ae30b2866c741219e1e3486650cf8e821d1c458856b0eda1dbc38686831976325c25f857f0a9543364048ad7219708c419e50c98ab61372863c5d30d2a07dc30550c5870a0f0a861c7230ef143061f783a7089542fe0358071052d) (ReplayFast.packedGroup 6 0x204e409888090a3204c4284839902620e2413c813104d217e42f887e8fdb217c3f647d390be1f4a3e6c85f0f99004644d80108f9f226c3e746cd912a1b32446c8930d991e8644686cc80b31e8402c479f8f3e01623ccc79900b11e5e3cb80589023204440f92a791721da2451c33b0d961d0419e863d0d8e18dc3b488559162228c42a8536a3531d048d4433b8e8a0cea19fc745067d1d6639f87588a671d0c29945378e8614da298c7430a6114d63a185348bbf172c2ef45e18b9617821c2c04d070911460268450a527011c949516b809245aa8e7c047239d48c62e99230a4f7123c93d52698ce249a28f9c04d23e545460249150a2bb012c8ae51918ba246428adc03922b545560269154a34701248d152958d0645e28a9c74d22a5452610c9148a273087c89c41f9809607e20fdc04b03f507f602581fc8403012c10043bf809a0efa1e1c04d07850ef602683bc877701341dd43c1809a0f023bcc7490ef1430e3a490c283ff012c0ff41d1807607422a5c74b0a9506ce2eb81b2871717541c540b5808e02d205cc0470171182e2e9860a8237012408d411d80920472090c0490241047e024811e816f011c05b40b1808e02c2059c0470165027e01b809e820f00e40834119809204622f4c5d10bd117b62e885ec8c13174c30446078ba6181a302c5d30c09180e2e98602839f00ec0e741d78076075a0e9c03b03a5075601d81d4873700f41cd4399807a0e621cfc03d073d0e7601e839c874300f41d043518e9a0d42878c73f21e117ae2e885ea8bdf17442f747658e8e1d92945c0472529463e39f928a8bcf19b42f350df8096463a3c5c03d21bd00463c58010a54b033c1e48488a54702c404392a18112197294fc05902021ebc3cc529d966a09fc56d529b877e17541c386eca533195411e823b0dda4a5e26084c3005941be0c3807f013d403683785f3201917de33e85f6a52b035c22a929288a311441c2c38507794a4e04480b2a52308dc1ae8276a51f011c0258274a4ab174c0fb9254a51b19940df8248a5171d0c3a08cdca3bf1c6c34685d30c36477a93ed27d2513013428847718d021c2c3b852878b96173467a528587de11ec22652838e161c3465e4f07865e3c1a79dc1151e754a06342867d166549fe7ed85db1f1949f638d85110a260e1c1de527b8d1a0fe42394f3b8a521442783c32d00ed3a367848e8d08923c1a796ce8f1e5e11247964f399e763a4c2248f38a4f33b4c8478449211149de7e48ea508923f2a93ac04900960c62939c2310682490e408881f248549c686b886c915b173434087131159474e2d388a1a3a62282456c1df0bed201e39f88ac8f2b1e54403526f8de219842e5873f10da1fbc44f85e1058613643ac526d8de219843a9c73f0ea549ae2e992548fb7222c3ed5269806e00f42508444a4cf0fcc8705265807200ec931cd531b3e0af46e9526184fe366a92fc35324bb00e401d925b8e02433292cd0d906e5495e11983408eab1cfc3aa50f5846643d292ac61b0e3248c2929c6692495459625e8530915b1d4c8b288aca4a349448334833911620ca928c5db20b5493e0cb8372a49b22ac40e8370a4971cfc8cb8752a49313c43764871837e21c291fc1bf247d491e15b86eca48b24cc91bc701246d0ce63a282330671490e45c9194a4830a9c1a982e290e319942e586f905360c742ef82bf0fe721c444587f2a47f1be42e5866504fe08bc2ef824910de22643ec522d84fe48b291ec29b063a0bba91dc27f11d548e68b1880ca23b44743665237807200ec15292368fc322bc3f0523786560b8291ac1bf1b3d48761028dbe8133016490e8098a4671a3c11b835d04f548c63448604a45f444c40a4d018ab63402916c22f04a5214e42988af10c216722f3c5d10dfe18842f3522b911621c2914c7490e9a09841b545f58cfa17d23cdc8970f360162244c4892403480402c520780b2481c0e052278de219842e582e1036a177c3a9922590de2264452520d84ba07ea3dac89b0f6922760a3920c911f228c44786cc8f5f22743d752238aae332a910c55918bd487e02c8093243b1e8c3cc521b8ac2312a90cd2190a9e155462e52199992156c62944a9895201da3fdc8990ff5485e37c88919132224436647ab91361eaa90ac36904e5484e385867d0a2a0e8c3b888750be948461188340a41f1d243a5858a8f4722743d1520d81be01da905c38d09b948264ff8a0300ed481e3e38798a40b43e43fc520380b2122c900c79b112e20da3e4c8970f9147fe5168a3100ed47f606b8076a3f743641b851f9829601da8fbc68f04ed47d619e91e90a6d47ce25f8387077547c618c831101ea04f408d51ef81c2068403984b2a3db058c0b88fcea3d70ad41599182a3d3204440f885ca3cf1d14867510da21a214a8e6c7152399479606f81a0908f2264423483590d620d28f1c81f102121de4458876a3c309fc12a51df8772180a456c8ad100e1dae3a0876b0d8e0ce28eec89f23b722bc4568768a3b3218c2d051d7a226227a1a0c7450681449e3a290dd067618f4893452f897a14ba8eac7450a65474e4518862a3a3218c8d647e58b9a1f928e7c0d50165473608882f4a3970e9c2fa51c990d245f28e3c1111ed147162478470a38709fc1ba51c187f210ea443c3e700ed1e763ce8058900b217c40247958f2a1f5a31fc8870c7d)) (q (ReplayFast.packedGroup 6 0x15e45e9933d174e156c5de8bc926b615ac84b815706d12ef62ad887f235e21840cb85a10b46147423d877b177a47d45d9533d97a64ad42bc867726b64cf41fe85670a961b543b2819702ae058c1b48fd0a67b2fa45e98bc90976153c0cb9353177a14c499e885b176622dc8d4535b8ef64ad29acc27f06e14d5e03584b4a62b0a9c16f52b597ce4ad498a877f17d2055c87b8ba0a6ab227c86b91a8a69f3df40c48eeaa66f04ec08c5315a62a2f9c2bc8bd30aba065c7f5933582c641f298ad2b50aca4ad45f3857917a61e2438b854d0de61d544548791113e1ef40cb93470b422ef428d84bf0a2604240c551198e1a446295ad2b517914bde33392c110fd4ad695a8be6a59318bc3ac52b58aae12ec9648b3f913e46bc2984579a56a2cfc2ba8bbd0af22fa42bb8bb3252a22c43c68785266a2f9a59fcb3f266e4ad45e98be90d9e1bf437f873117ce2f6c33093150cf619f43418b8d1766180c2bf83a3177a1c3497b53498d36197259fd2b517a64d245f3934f0a9a156c5d386770eca0d5c1ac8ba115162cfc118829d067e478c45c877b17d21db48d4870d176615fc5de534fa66e2fa49a48be717a64ad40cb9353177a15fc9a78bb3235215ac45b87910b4611ec5d3867702c61d929a9c70d0a3a4d463b691070b414d3e5f48197256a15fc5d991a9116e1e442d1847b174e159c33b8fcf0eca4d361a18368a66f4cdc9a4d2b50e9e4d243c4534b854e1bb29a4cbd30b0215745de8bd3032e4d1e379851d268b1d549a0c8a10b4148069008486a56b4d045e492b50f0a155c5f35341a56a1dfc9a08be8a687216c45b876ca6831e145f39343176615ec5de934123794d0e8d493418fd24b2295acbc917a64ad42c5858d0a9e4cf65e98bc9267a2e9c8facbe910fe216442d922b116e46545c6872507721a4c8fa8602a67b4cf45e4533f8cc21bc43ac533d87f22fa45e984bb26714cee2b88764a673065c298885d10b646bc3e188b710c206348ca876f0b4602845c6867b08f20ee423852b5a56a4cde3bd8be6a5d7021c05c52b597922f4c2a9819725da2ef497592b4a64b12ec99253358de64cbc545456387fa158a990c71926414cce1dc846ca6571bcc386851d265616828fac61923ea198c5ed533187060e62997c6690ea547768ee8758a65b1bec44853258de6155c874d0cf21d214d44589324a33743ec3b644eba33613aa995c86310c21e3486b93298eb218a43b45327a1ae14d4992c6350ed14c8e31a876ea3eb183430c91f517b54c8630c9190a63f216c29853158aba1bbc37f8bdb0cc24c6a8c8c6030c12190434a9191262a07e298ec7e90ea54c6e3ac9319913e435c3b753178356073a98ac1a70bd14c4e1bf83baa623157c962847b257b4af4454530f8ea64c368eb833aa617198c28e86f70972156c1c884dd083a20ac41f5309843e07e2983c8a90eb14c168c38534a6071c0419a53018de64b1297fc3af24254bf68ca854f1162461c95652fb86ae0da297cd0db08e14bde28e855d0de612e427487590f1a21121cbc675072e325a97ac88f11614b5633992d4a5bf0e4496f52f3810a02c2978c0f525df04f408c52ed8aa614748ecd0cf23b14bae42d88a925914ba61138334a5cf1e7c3e981e0a5cb08dc1a848119022228a971c29d06754b8604280b8a3e3198c8f852df8aaa4aa443f52dd9162461c43f52db8cd21d6296cc217041217da867d1870f1a433a864c3910a3a12e437b90c8a5af044c3da8796a5ab1c0c64b52d3810a473a968c08501654b3e2a883f10a5d4ae62a892b8a59b0a7419f52cba21a1682964c88915154b1e26e884110e54b162af92c38cce1d6244dc47b11354ade20192b6a583459c3ac52bf81ae02da95ec7910b394aee25e855925730fc429a45638ac6152a95bc5650a954ad62c2858117664ab45e452b3832e1682958c22103ad4abe1148626a55b12ec955c3f30a694aa626e883d10ad4a960148118a54703d408c52278cce157c3a852138a22143c2618118a41b15d425f854aa3eb1bdc8f8c3910bb9472e11081cea2eb211c274516581aa02da237c64f08dd45861bf83bea27b216c29a410f8216043c008879690ff0fc443f512b8e82484a891c045254902660178098a23f1cfc91351038e8a47d287ac73f224543ae39f910289c71be427150db808e4a8a86ad27523e1433e39f912a8c5b18b488f50cb8e7e43aa862c74121b5430638891ca8f1f1a143c748af8d0a458244ec04d2189226e33f90c08bef17342fb47718e821dc244cc74521e917d62e685f4912f012c9064895844e2272449c74122c9222e3a290ca8a5f1d0c29748898e7e4352440c741219d21fe3a1917490fb058489e486b81b60a5a19ec745067917762e585dc820300c408041c38066070a0e2c0330389070601981c0872700d41c94097805e025a049c02f0125025601780948227010408940ab807e02aa0f1c04303c5079602181e483c3010c0f041e78086079a0e3c033038d0eae02283aa875b01141d643a9808a0ea23b6c7410ed91e8645787a0908722bc42147bd915e1ef23e5c8890f951e9e44487a69043225c43e481f912e20823d8c8970f611ffe40f87fe8fef207c3fb47df903e1f7a3e1c81f0f85212e435884a908321ac420482d90d620b23e0c86b0f8118fe445863e8fe322643f8483d913220f2437c89910dd) (ReplayFast.packedGroup 6 0x89c18d839704fa17c41fc93eb08e622742a693e8872f325c1cb9160a7d7098406a828ca7c3123c34686710d7609f41fc831b27c20e5c1d791430a9a4f9c9f4d24d0eb649b43348ab0a7cf330c6589195117220749f2c19706ed4f861b6825906d20fe43a6865d0baa17441ce83f908764b660b7843e967f00f401b843e8f6f0bf412e8bbc88c308cc89487bf067903ae2a68b3f01d615ac2b4856508c233b46778c5b0de6199c3ac938b113e1c3c86b8579275a4e9c592446181d615ac2a684610f6e4b649f08cbea5b315343798755113e435c44092d9274e15e29f0c19726a51ede075856b08c215a42a6857f0f6e31a464d93df8d0611ec9b5c1970ede4cf688385a28f6f153437987b7274e15e4387936b27151ede3db88b10f1a1d52230c0eb0ad215ac59f84610a9a34146358197267a1e442d085a30a3a11ec660857f19394ee63a682ad18c94b669d691bd16211ede9d691a91611137e25c84de8ebf04ec08f428181a602da075cb3f0e9a11842a689f113e627bc4fa8cdb0e8216ac663858b0b1a13949f0857106ae1d7c62893b9032e1c6c45a88b3116e22e443b87c10f2220742d085a307aa148424193df05ce0ab49d38b1d02a6053c0b5818b22f64eac28386ed16f212dc94b86fb27c633542e6870b112203ac08987b70f3a4b6414053e38d2607d430553df93ea27c42bc93df21e62de29efc74d054e4a649e78153029e05ac1b6818d22f61a6c05086ed27be4a5a9f0c5ab167e1e229edc6930cb94f663428768967f1dec2d5853b167d4f5614d9366a3430ab41894b3f88c2153466c8cc7032e2cfc3bb93d5194e15e4088816523463d1a421c51d1086468259fc461198e065c66c854d167e15e49ead3a7163a1d5c55f4b3f88c2153459f8889157d2cfe2308cc70eee065c2a688ab103a2cfc879875716f22c749e8c23727294ee666d858b0b1a4654440876f19aa15e434283b91f6a2c7299ec8a90a9a4f1466d85650ad233bc9808c6a967f11842c08abe88c315342309392966314742d0446190b622dc42e91e3167e15bc598854d27a2118444593bb15b91186296858d0b16308461a93d5110246543b784610af230b434293b8a673198c9cd4b31967e15bc598517f8dee2242598d3d1167e14b42a6858b0b1a4e4c1ab85710e8e153442b885d10b646bc3e1881d116e21843af871b267a22043b791950eda15e433d86850d8a0ab49d393d9121e244c59885d30772182c99c86ed03ea45fa99ec71b0a9a33bc63581970b420fc428d933d274e2cdc0b28add051e09fc7cd533d8976065c5288a4d0e8615342bc933d031a042405093db279e4a640a9814f02d60db48bd869b0dda4a5c9ef90f317294f7e17182df034e0c6c13a93dd84fa0dda9edc2990dd60a9c28a8b9507721bec9b38b8ca7b30ab45058a0f19de4f3c3b7835d0d0a2c929ebcb8319c206fc56453d58eda1b1499c53d382221c5417853d18ef62cfa9e7d29906a12cfe2d58b3ea74f0ab41ae93a6a79b1c343b653cb8cce1d6a9e4c0f50235210e2d0884310c14f1e36286350a692cfe59f854d27254efe3879324967f21748f193c7167e4efc61942f1863a0a6c1784b3fa35e21842a693c719da065c2d087890eee21648b1851d197e161464d8b3f055a2b6c9d38b35253a09561178254a74f05c49724b3f8af21534296885b274e1e249e391af10c233b40cb85a10a3a32fc2c287770eea217440e87c3031a2cfc050823704ee4e5413e8b93063a0dda9e3c85b11524f1a9d5c32b27554f1e2a693a4a74f22dc3b3858b0b1a4f148ca88810ede33fc2bc8685274d4f1645b88a927871dbc3b686290d7a1d629e0cc0108f62fd29dfc88b15b54e3e9978a96967f153459f8ced19364e3c59a53bd855a1bb29ddc85d10b6478c45b93b0a7733ed457b53b78d261c941dc8602a76b06fc37c85dea76718f419f53b18ede4ebe3b686370d8e0cfa9d6c6850edd4eae1529146a7531cc430153a787723ed459a53a58de61d529d1c6ff0bdd4e86152832b05b94e7e0df82bea73b19843348ad0a72f1a641b08778a67b4cf42994b3f8a9a2cfc9cb856d18d61bcc97b539b872217829cbc789167f16ac59f536b8cce4daa9cac35322a52cfe3ba8777167d4d6e5ac847b16d12cfe2a684bb26b62cfc9cd535ba6b6161425d8531032e216c45492ed27294d6e9ad8197272d4e6e4448ac8a6b74e4c9ad885d046e1f0c40e818d014209dc13e8374a7330a9c94c9152a72f322437992ad10b622a496d8ac885030a041bb539591122ad29add35b272712ec298535b90b622a44448aab26b6299a9c8c3470dd94e3e0cb935aa6e30a7c9b8533da67a062a9c6d1990cb94e2e3ac87e90ed94e2639286eca6671a4c99953878e0e325a990c6ff26414e1631c8534a7071bd496d53818cce316a9bfc17106a14df638c860aa6f719f49b388b322494de614d86f526cd4dde3419124a583199c960537582220e9c2765373827204629b8c85d10b6478c45b833f0c6e44929b7c1df04a54db6387885710b6224445b863322494dae3348a9ea6d321d445653678b9a1c4c448536590d21db2343c6f50ea90956054868704a94d8e14f91cca6c3044438a91a1897246829afc29f06754d7609f811ea6b70fcc0548533031a4cf63e1885ca56b036421f51f58fee1b325dec21d03fd15e695a8785256a))) (q (q (ReplayFast.packedGroup 6 0x2e346735433a866153c2ae8ac0a8672aec2ab8acaa8630474a17c0f901ee1bb2a16c23503e6111634a827288731114323843c885310e4214865ca8570aa41578334a85317cc0f147d5904e1f52a13c6490cb6110234fc6a90d3e1972a12c2d5020d11d638385ee88df11bc23a5423808a01047bb54218d221de2a0fc79f0fda0a1aa0ec0e30969506e06e84b2a83301d4038852aa82f05240d051458c82193c2204fc9a17e06826c3c073034122768898887902a0dca3e8c07500da12ca3e5c07103411f161e6879a8f631bd43a94433854a4fea211c7270d2a07dc30243178e0a1d92187c4230866197204bc3170dbe0c3a02ac0d11139014e0298fcd00aa0f1404b8fd3228a0f5c1e98fcb1f8e0dfc1cc87b10a5612341dd47b981f61bb23d8c0531f9a13d47e845fb8356074a049c101000e024a248c675085b1bfc2f441c3860a0bec376409780a61cdc7e6405387aa0f2c7e58fc900a6035c75280970f62070a04bc3d51f96014c06e8e5b01ae3a940718f9d00da0f447e383cb1f920dfc1ec8fd3078a36146c3840d084210b424883bd0be217ec2fe865d1f26025c3e881a31f0e1e9e2f1839c812f09147c385e300af06a40e840538f4e3d1c1e88fc707963f241bf804d07aa3f2c1ec8fd300aa0f146c28d87110e087c112822b04523e4c7c38fab1f3a068c1769413081a10bc210842d1cb609140298ea508b20ef42fd87cb0cb9014e029805704a201ec04b81e083870f647e983d11f8e0f2c7e4837f078a0e6c2f18f870bb20f547e58057077a1ee42f885fd01ba038c7c98e5b1f3a068c128824503c61f140e147d180a6015c128807b03c6025e04b87a30fa11e9e1e58fc9078a0f547e583d11f8e0dfc7e884570a120eea02ac3c50f4e3f341e583d11f923f1c1bf839d0f4e3f341e88fc707aa3f2c1e2806b07b23f4c1e58fc906fe01543d883bd0c2e12ca3dcc3bd0c2e12ba02ac7a71f9a0f447e383cb1f920dfc1ea8fcb07b23f4c02a805300ae0f141cc839d081a123421785e307760ef472d8f8709ca17c42fe8f930346505c781813902863d1c7d582ed03ca1f443e987a30f72044c0038094a82f1e9c7e683d11f8e0f547e5842b09a63f3a3e5c08701651e9e02b83c5027e052c0a28f471f563c0c29487a70f963f2c1e483cf07ae3f247e38fd322c20ed42fe85f11f260bb41ce85d90bc63e1c15e81a3038a07943e2c7cf0f891f2e3d387370f9550561bf91610c320e723e5d1450f63115c7e847a78a520f14a0a8fcb0f4e3f1c1e983c71fa63f241e0806b0c36170425947a78a5250547e5806b078a1e9c2e084ac8f4f1e9c015813f1e8e051478180e902963eac0388055072a1f2c3d287b102020ae415e81d31f0d1f2e29494151f9610bc72d87a7081a00940358053012a01ec0598ea48f4f0f142949313228a50547e5813f1e8e051478180e902963eac02a805300ae0e64206842f1cb60e742ec85e31f0e0af408087b30f4e1f2c04a8009038950561e283c9079e3f249898fc6a8270dfc1cc40ab80f602aaa08c07d01a202ca3b5d0d722261daaa07c6e90db60c52a06c7452812502e31f880d116a1daaa04c6c30d92501e3b49405a1f60cfaa01c22103a550068cc93daa7ff088c0e853fd85360c7415f53fb8e3a0c429fcc55326c94fd637993e18aba1d529dcc0df1045221e01e8886913b01f404f404f8d1a123c338804f27712086056836a8f6f12fc28946e189921bb21cbd11d113106b691285dc809f1a3424783f9035a11cc338804f245106b60278671091e1a3439c86bb2452123c34686710e721aec3bb804f07f22cfc238804d0f0e1cd439781ad072e1d349fa836b075e0a2c7838368872f013411383f90cba09641cb836d05ee141c94d41ad844e49ac370825d03f20d9c0d6874d0cb91b8618082fd24610e5e037828c809f1ce41cb848f0ce21a3435d85d10baa0fe49fc804f27c101461ea8e2e809f111c1fc85d30f6e4fe43708473113a4ff411385d10bae103406d81d127f6010c411804f1a8e365c7178dad018604d41ea80332801013e02183d90416184c410885f106e013c6c68da71a7e04d401980bf0f3d013e2438051009e4ffa9fdcd991b7636fc698821107aa4feaa00c20524014ffe90080c3019a34b29fec40d1c4e36f471b820b07ae35049fdc0c3090e20dc4108612a7c310fc1ed839c8dc31b6c37085d307f2119c06a93e0a7f3089c1fc93eb08e10e5e247867107f21a341cb84710e721aec11393eaa7ef38746de85f31c6d4ee639c86baa4530354130922921b50e5e24786710d1a0e5c3c3877d0e724ee435d53f58e9648a42c58472a7730fe42f884e522c210ec9dc85690b154fce17f811ea7e31e7c42f8614a773089c1fc93b8a7df19a49f6c6f30ea54fa67d190370b3640d29f0c26127c2458421f93e780fa02c28b0c3db22c14f86113804d07f22cfc1d78077027a144c36a86eb0dce4f8244ec5ab0af622729f0c50727734fac2394501873a10ea1cbc04d0be2123c33883f9167e1a3418d87830f0e1df439c87350d7609f49f083970a023c1c1d793e68a030fe4338848f0d1a01bc06a80db051611cc21f916106fe14021cbd3e1065e123c34686710d76089c02683f9167e0e5c1d983af00ee035406d828b08e610fc280c50106d64ee42e8839c96eb1bd45ba43978be2123c34686710d76) (ReplayFast.packedGroup 6 0x50ca124433865610ca860c67f21814f8e39393e2815702f405555cd844207429f9c13d27e517de38585f68beb1c2c2fa48978436225aaddc0d12b75513610c944ca9370f6ca4d55cb87ca532aa10c71f28414c4e1ed931288a30f74228515587b645528a4c03b2291572638f9308a1c717348719194ab8f1ee4046815cab330aacacc55c5a27a203aae1d1e311561d52ae0d113067d56feaa78602a80f18a43189406ab7b1c9c30540e582be059c07251f9844e47e2177c88f0ff20bbaab2c3992aca0e72addc07d28221a6c05855b98d364bcaadbc7250c1156d6020812b0f354e1e0e7938703a14a86346829484db08e413692a0ab67012c01681f5023156c606b845d25a156be34686bb2b5b191c23955ab8a4a1442ad4c69b08e1569e06a92f2ab4b194432d8476ab4700841ce55a184d21972acfc71b0a31567606b80b4ab370234045865cab330aa4016559781ba061aacac02b03a1564e06b84aca40b1a341fc86710cb90bd614f82f5240a0cfa9a5c74d269556462b88316ab1f054c0a7917aab1b19c41fc927b2b170994ac4c0d521b5561e1f7841c84f30f741de427184f2194413855858c32108aa53c673294d560e45c876e887b10f4220867529355606453957fa4561782abec2ad25c955ee06992d0aaf312fc2c0854a9977220465d91bb8f8222da855d1bb1e693bae77590b3089242aaabbc6890c0555d68a895150dd955ce284811a85ff04f417f8118aae30e64aa7838108d955be33685e8aadb0eeca9483be8f7303f43dc556b882a559e03d9566aad301c403681a0aacf02f404a55658cea17a2aa2c37d2a89558e0d181e0aac30f7c03b45b38b660682aafc79d109e148aaaec45d01ae02caaadc7330e5a50baaacc4a50735555e21d9218aaab0f9c1ce555387c20efaaa8c02906f6046c27283a8aa9f0dfc1ed8398aa9b0f94295554b8192104c04a55498b6a0682aa3c7210b0a5472aa2c3c90751550e0a4954181a60682a9fc3032a7b087419a553ba85e046aa9cc309061a1bb2a9bc3df077554d6076811a86030c0417b86ec8f8b01143e255338e020a9c27b5531802a007403b552f83560adaa96c013003601da16bc2d705921bb216cc71b0e320efa165c10705960b64376552b86fe45841dd95298d261812041c08101061972a93c4f92a4554961f4813f09f214aa3d3c3e70f4d525610c9494aa4704fc9e45521806e036403b551f88aa117c32e551d8d2e1de2a8dc585272d5466118876aa4370e0c1cf5219aa3248642ae921aaa33155c90c446388c611a432e426584b6099432e551780860f342f9879f0fa60792a8ac50301f2046aa89c0f522d5446e037911aaa2307eca87c0230161543610281a30389542e11582230bd1542625984ad2a0f19c422155059b860dbc6e95503810a45eaa80c32b29b953fe024804b281d53f606a829504c2097c9fd54fb817e34faa77cd490262363aa75d4eb1c320f3c717521da9de48746d654f9826a04b46ad54f781a24f9aa01c5d10bae500aa7ac0cf018234faa79cdef0b3637c2a78c3911bd553be108820b1b3153b601a80331b4553ae1eb83d31c21481e0d19206a9d303140668d2081271e6c3cc87a50f5e024aa73c435073d539601880351aad538e16a94dca9c353846e882071b7d538610a820b1b5d53261ef94c8a9bf38ac2cd8e32a9bb17442eb94b0a9b7444c3f754d988b20ef2a6bc5db1b11535602280411ad9534e36d86e70ba6175428a851308ae0ef2a60d4d11b2253046c754d1a9a2166c2cc8e30a9a338a42cb8e2683a717442eb822503a5533e26b8d8ea99b1174a0854cb8ba217541ce54c7a98e35f242fc85f0f3d53262e985d509ea0efaa63c5f31b15531618d8370a98710ac1f1839aa98316546c654bf9b5a358415e8de4a97b0f8c1ce54bb916243e419d54b98ba2174c030805f0c4d52de6f2836f1ba152d66ce85db1bad52ce6c88ddf06de37320a5c6db0dd2174c2eb8071029607ec18a54b18446074aa57c6f90bb60afaa56ce211c66139c6ba54ab90ba478c19d54a981c612caa53c7030ec952960aa81510059528e90894a1a45e0dd2a4fc6410c9209daa4ec1af056d526e1bf839ca933100c239450da85e0462282c5050a1a1bb2a4bc21d03f9456e09c915aa92b069c0e75493856608ec1a853098c164c2430154918bde089464b53a98e324ea4376548f9cee3ffc1229024a91b036c071843ea9171cbc39a86eca56b038495a54898ce21294a43c0d90881521606992f2a90712f429b548187fa152aa3fc22303ad51f638e8312a58314dc42d88b725294aee95d855925814c7698e8768a1831734860547b8276046aa3cc75922ce4aaaa3bc759113e46bc29954758b021de2a39c13d023d51c625f850ea8df0ee4392850ea8db1c74a34546b871a1772a34c74d2779519e86b9194a8cb04447b045638aea158aa31c7690c6e0cfaa30c7250c05517e1568350a3eb4ff414d91f4a8bb4cc41cc837f0a1d21ce9158858905b20b4439545b8462501aa2cc6190e79515e1d39295116a20cc225545590b622a43ad54538e921c8ca28c2a50dd9513e118833ea89b069c0fc544b891a4702a24c38d0885511e36f82dca88b0524a21c0e103415106155810305bd50fe36e873ca87b0424189543b8e3a0cac863543985320cfa9ccc74d273150de2ae875aa86b)) (q (ReplayFast.packedGroup 6 0x1b3631d86cd1122478c45994628c7718eca0456fb86a655f2b7cc6831609570eae18898adef05b422056f58d1e46dab79c66926390f9e1f394caade31b5428c56ef84360a32b33c5cd07e6599ab76c7490d3246dab75c49f07395ba61a4865cadcf43e43a2829d0d92223ab72c6170d755b8e25c862caa1301a401e803700c6542459f56478ce2123cb2356e1a3d24e4a972c2a706a64b92b6fced11ed206247e756dd891e0fe421f510387e6440ab6dc3e3074140ce2cc9032a597153c96596d0adb3153c9659392adaf065c1ba5449811e5122b6ac7b92b360572b69c3572af94b961b092e4a567153495956d18a9e4ab2194c2a5020a0ca416f56cf8d22180ab66c54f2566218cb65d18727255b261f283a090a7156c42956c79032493a429c47b10a621fab62c03d007617bab13c5d12d8917a6b1385e8ad8b4d2c26085e902a6072c94b510da566443443f52df89764b7a890c78722414616b0481f123095b0e1fe8440ad83050c08356bfa22657423fbc7550fee22aab5ec68f06d95aee37186e724095ae63949298ad6f09f435d56b38ac2155c62a5679a65e475cae85121acf21bcc3bf96b3186a2b74b5b932e8c5b1cfc14f87150c5a44843a956b7913e444c4458adca1eb0a7c37990f4ad67055cb5956b5891a1722b59d6790efe336c3798add265e5ac644f91af2d3d4bde379855725ed5abe1c8860d09ba146cb5156ad8d26180ab55d5990dd954d638082a5065650ec17081052a69596625c96588d9318ec364833ea1eb12e487a56a98a4a5a9e38d87b6ad4b04240ec8318ad471c74380832b0e795a8618d873cad3f155c9c9569d8dfe5242a1fc6d5287d5a6e1c89586a417146c90556998d3611cab4bc15716f95a561b69394ad271c643015691a35e21fa36bc6d70dbe1cf2b47d1d7265d5a2637985572d121d528acd159064d43d638a90f4ad1b012c026860aad171d4cb32889ead13227c88991af0aae449ab43c07503f55a16452875495c72b8c13f8a76ad072afc13f8b1cad03069c18a567f834e07eab3ec72128e159ee1b78fce903f00c401a84e0872720dc40f8392ac0b0d7cb0256798f0e59ce3bf9672acef203c42d9100aceb08c486e56598b9a5962b39c7851a0957e615795f8a48f47a49714841805200ac92347f590821fd2b38c745053e484438a911ca7431c049d0566f8e5e0b2ab36c23306793f9e26b8fe6911b1374420888cacd7173433f863eacd312fc37656678cfe220ab32d1af2226449ab31c02b072a5242b30c2b10059597e34d84030aee57c411a84a2acbb1c9c304565b8d36100c32e5591873a10e2738c6772b2139be73884111cdd59663888890acaf20348899163102a094c1b881d906360c42b2ac6910e3e1812b29c0ef020d59461f283988afb15f4a8e489d913a4d7ab27c23503e606ca21ec43907b610f2ae2c2312b89580eb01815ca1871a641b190c2ac97027404d80b0ab8b12ec2aa83f12b8a43722f4c4752c9617a2b26c16905c1592e1f38398ac931234b23c3f908815916014815ca0a74e1c2f54e73a0a6104c73956438c8e1aea89dc671227559063929230ac7f01c4035828cac7b036c04f47e3a30e1f8ab1dc66b0c7d58e6113828cac6f3fac2698fe885ff03d417f4ec99eca0624764510189760fcc29b4ebf9d7e06247ac50098e0e4402798c1df201110de26c8f30884f109c21b865cac6b173438981df05dd58ce38d8512ac630bfc08c810505bd58be320864f08750e061c0839eac5b0f941ce562b8c3258a638c86049ec7061c06d906e9d8f3b1c7e081891ec5440633a8c97220217a2b13c1cb005958960e581b2aafb0d74abe5607a922581c1cc562387020e62b10c6ff0c324c84b0fc5e90bda0f6c1bf8675073158768158f1509a640a2b07d60f15b9586e0a28106ac3301341db802cac2f08740fd561584e609c434d92d0a5f3194432a865b25f1584e09f811a888b07dc222561184520a5ab07c27f166d128e251854aa54b01cc952560d81c60a5ab05c3890991582613991cf04f5581ea48807507ce073c2f45605a8be19448615603804a1322b00c7430976223aaffc0d5052d44060e59100a92317bca4881ce8bf321dc2fc5305a2f212f498288b0a88f1b3ca2355fd827a046aafdc70f21ae444c3b48637068157e611a81f103654c3e936889f2226435c3788661261e0cf436395f78c6e1da2afac6610de2177aaf9c5652be357b4a5255ef881200b2af6c4c5080e152aae4c02b070e5722251c6e70cb91276251849cabd71a342bb8472abd31e54ae855e784fe08bc94655e5846649b48eb8340abc71d4c44f91130e1e0d0431b931cabc3227c31b95c0abbf1dbc3b686370c6a1b1488155dd9f6a108caedc3e1077557663a995d78fd22202aead0f10fd24eb22b1c4bf0ac512a63ef88aa894f129c25455d38f62475c44c55d1853a513a087c041021d50062e99400a79f1d349e7512b8b9a44aa871c74121c5571e32b95c6aa2f082ca8b42cb82860b2a9d4c5d3275147662a791d8a68f15749a3536d8e824db29bdc74126f54a663a69298a537013494d55338e9a54caa2bc68328ad50263199408a5bf1bdc96f55c98d225722a95c3db2a5550a61059428a82b0f9ca0a50cf8aae433aae7c45d257d56461ac9590aa4b04e4a9a45ad8b5a5492a8dc7212a35052e09f814aa84b) (q (ReplayFast.packedGroup 6 0x361ab25c48f07f21a3493d846d2c96526cb6e57e389725f8abf3c8b527595f9625d83910aaa1382928d2511ff15f8e28e84dca8171d0434183ef281518fe1f885550976198c1c887410b96303443f92df10b2215c915882b0c7e20f48f8841f083a19f4270821107ae0324098885e8bf317e4276511d8e820a7c88e8340a67b46a40cb933ca3cf1c3c8f357e18e1a4c92befc70b264951e625d855728f15f763c891acafb75ac4a1b57d98ac25e148f857d78976153ca3c4757832e1d5aaf1c70f2bc55f56347913aa19722a48655345832e4d12b89d71327dd0fd61d98518872712ec452889f107a46bc26e92ab21c20f3c24383f507255ade23c96b6afa7065c59857d18ce25bd295bc577256d5f3e3b497cd8fd24fd2be4c1972f8b4d049fa57b99f9a40a4a1ed63f23c94d46445827f29414c2ea1e818a98630c6c18a4c2f837e3032121c243083d30b623d83ef2615217e42f8612983f30b45f98783185d305e0cb9350981b21fc439933897ff15a487f4bf3af923034be28c1f17fe2fcc9fa889f235e435cbdc8c1721c218d43b78c310efa30b2bdcc3fd0ad243fcabc97b8af971a5c23657c9af8a307cbe3c197268d5f163c38c2c97ff5c7444f91af17fe21fc60b57c388da5f061ef83be97ff5c744548791113e435c2b097c117fe100cbe18c1f032e2cc460690ff0afe5cb40b7840d0b46399423c8413185a3f74346954f08d95f0e2b290ff181a46f489057c1a35244248908c1ea213065c88457bf8806160c2a557bd8e361cf29fcc78d25894c1e4318861230e435c95c86c50ed9472606f829690d321a48e493f90ede216c35e8629260d5eee042815caf732ffc8d48c309a0311ec680579fa2365e7abdbc2352cb55ed614d86fb111d5ece2b89096af631dbc86788b0af5f0ebc23755898b1611b23bcc7170ef1481e1029206a5430354ac492a1016d5eb608f81190e3650babd5c4fb08dd581e01280232c0d5ea61fc848f08755d569c181bf2eaa22929a4c23726915e9e25e92aaaccf599c44f568fad1e4842bd2c3f10c7d5e8e8b794950c09599e3a19666adeb1d34b7a539b8dee4e6ab31c6752cc5596e3a5965aa2771d2c89d55eb892e57aab72c66d2dc954269349508a7131d2c9c453398dee4ce2b8ec6f32e395aa62ba96a8adbb19c4b6e51f18dee47c29dac66527695e86331978eaf3f0fa425656cf8e3e5b3abcec48f08d95d5e3349756af1701ccbc5579ba89a587abccd1870a5d5e5eabc90ff07095e5633996c4af1f0e44bc757938f2a0cfabc8c06b09595e3e23d9586af1b156c636578b80d612ba7d3c8630b391f9e41a87e68a1b1d2439086ed0a323e9c09f850cad6b15ecb5a5789a4321682bc3c1970b494c369868754aedf1c94bb75785a44a1d62bc1c37f07354ece87c918727655e063468470aeff156c55056e58d125b92a35c6bb08761834a35538d8d1a4e329d9d3b30a6d5df63e3887aa3cf0a7c3a2854f0976479aa04d4092e415dee02a963d080a11caaefc8a321f6577abbcc769232a1a0c64c5777a3c622e4407885b097a1da4bbac6350a6d5dce3478274aee31a0c555576f87721462bb6c68316d15da63429768abc70a7caf150aba156425abb5c7250d2a1812bb4c6831615223616a81868f4303bcb0d46078d12181a2e7c5cb072222320a6c10502990a862e782a10f415d8e04d83ff0881460e33a91832ec600b2bb3c7250a255d9609c811caec70e5421d5761853a5cfa383c66d0bd31c1c2f4575fa80e4c729b6c29b26d94e262e99388aebb337c1c88c58a8c31a54a30574d8e4a5d32badc6890e4a185c3015753803a5d4abacc0f702415cfeb9f833eaeaf4844b9fd1d70eb14776b9f862b0c664772baac7f1057d5426338803d006e5b74a84575380ba041a99dc67726754db69b68530aea30ecc1c5574f8d063222ba6cc972a9e46429c4c4bf27115d2e1189110909350bc09045f98bf22122ba4d4112b621102b3ec5812cf9479e8f39385116618cc448574784624fbc8eb833eae8b1d14118963b87de58eaba1c725077251bcba0d5130a315cfe39f888f112222c4994c8a52651224e44984b122f11c16382835527314e163a1876911664e14458573da2920c52b56c7272d591fce0df93b50fe60b0ab9dd49b08755c0633b9700a9b70a7411881bf067e536c16157398d0a460218bc359062d5cde44888570a695cd6050827aae67444c4365731a8ea193cabc572fa1f25742964d713111143762ab90dd101e478c42d88ab259145d68ba88b2ae5b059487f572b8ad25202b94c66d192d5c9e0f88310ae4b0e541c555efabda57bc2a5572383e25822b90c6830ed14b2696490e0ae3f4e743ac571d8ac24b0ab8dc581218559861579660ae330e447ed571781ae4bcab8ac7210dd95c4e8eb888aae231a0cb79540d8cd650322f4d6c50bd15c3e16686ecae1b0f8c23646c9a1f21b24442536f82e2152a81fc22f04fe4dba810d02106de40fab85c03b00720b8aa06c68307de5032b84c5832a3951d63909474a5bb4b743b64ebf9d7e3e7212ac27f04a956fe34495bea303460443f55bf8c2e56fc64b5707a77614c2b82c85b10fd5c0e564827f16495c062b38764a70b22448c39384adff1a3424786ba8d9b1d0436655e3a80e578ab7ed343112532b68ca8cacadf31c9c91854638d0a5be2a04c4b12555) (ReplayFast.packedGroup 6 0x1cf40ea814aa4c333c452a8a59311a52cc172c54f19b9052e67882e505720d6c67885d106ba625cc498adf1672052c8f2926085cb0ae436d86e90ba20c441729898b1370ae43f9878719e25374c4cc163312f1744c4981971af562566d682451a51624e67e9891837e2b7ac47c553311a334a910d88f0aa64882c47cccb0abe3152c1dc6530c8660eac46c5d70baa5292bc2d7850bb9622e09a955e857f0a7415f5889837e36b2c43c17b087562162e885d3310701bc0368626b103065c672587f8db61ba4130825f062161f616f815f30ef54146c1586f8ba2175cae647f38fe630d4c378b9530ee190c369986b06aa4c540b58764b0ef61bcc3b587b837e2b72c37c7f3186a61ac15c85d119f6175c56e81d5037e0d5c6cf47f38fe661bc15c85d119f6175c56e81d5037e36746cf979302c635eabc9c231053a0dbcbc9928c8fe72e543f9835930d561e62e885d730651fcec3787f30ba233ec369986f0db61cf489087892676572ca78d4f118d561de1958b94b0eb36ac2ed8e14b0e7194c2e886430baa0f8cc38c441073d61be18d85d119f60cac5ca86f9053a2b740df82bf2d7f5afc3f7550381ea540a3f9c60d0ba233ec2eb8add306619949d08b950df2498c14e80ff0fe537166ea8dc506de3612c35d1210f1156f634983b92b79619e15e8ffca7331c04b859398abef1a3c94851fd87d247f27d1cf8d1f46091473155ad8e165022acfc6412b59520613f890ea15f0b4c19a4c65acc231924b7c6230c4a01da4b5d0b71dda1124857452f92ee14bc3c3896c8a5f25bc4be98670b260174030852b072625bc4be852f12d61c6cc2b86eb0ae20e4c025804920323dfc39d9057062a0bb449d496b8a9a43b42a7896aa1db12fca40452f92c6156c4b183930092146cacf896b21da218c430852f230e435c4b292b9232a12dcbb78c1ea1db0134023859d21da11e42378964ab3f0e4c961c04d0092567a4b7c393009a01244b7896b2586567e25f959ea587164cc36518b8e4212fcc2b4fa7880657da5f0c69707f211da4b7cfa712c6154c1c9804d008e146c4b7896508de0fe423c84770b3a1a5c349886130d626124b7c553009a0fcc4bb877d130a1a0c982918b12ce19844b7975b30dd14be1f9804d0092218c430918721ae4aac2978be1096e259c4c287210a313e9e1c9804d008e146c961846f12ca11ec7d352c38a3611e47d3c5531f4e461c3c692b90d7e4b0ac37d7df183d61aea338c1e87270e4c4b285af00ba0184c35896b0afe14aac36c06100ba14aac35c52d30d3007400d815ca38b1a34026804707f247121c9d86512fa1bcc2d783930c0f15744b643938a3616bc4b6931130d2176402e804d009601843aa889f1152435c3c885a10b3a03344bb86210c0e14ac60f8393232a25ac2c08984b0d325bcc32897d12ee012c9358c1f0efa19842d7896d130a4654458878d286d619e3bd8984b0cb1e0c4bb58638e321864304471f8d221c7cb46586183123f7cc2fc4491fc53a762248e9cb0bb3fbc2f98fe0b0b7186cb4951e1845e4782c2cc70f2479615e024804d0a31145e3798516b0ab270c4e0802c8a2f266428b8a34b0a71ca415786ecaf371bfc30c979ab0a3099486d537381da4dcaab0c04d2ac1613e1fc842f06fe11c2bd0c55b2f415d0e25f9742ae6b0764b9a584d827a4f22835d06b1e4e135c83c572fae5e22c23cac8990f2a579ac25c19721e50bbe14d86fb063a0bba881c233220548e63409238900f1a1440357778e1a5dda871c67d046219ac87152c38ab24b0aafbc69708ed4ece25e977727660cfc45895f6b0930a7437a973eb08f1b043a942f582220bd23f2c7110fc95aae380874b0ca61024b55584582ee0b8ac21c4b90e1a1b32c20d5252e7960fe0fa95bc8bd3131426386470bd14cb625d932cb07b035414a583b8136110ac1cd71d244a4ce2c1bc8a724564ed2c1ac231100f201cc1a86c1280960d63b486bd100d495e8f193b0a473495c0ef923904a560ce11281d0a34f43cc8d390f0a3b71a148e19823102a1af48ed583187f65f42c17cec51f6e60b60c48f60a2fb46bc86b917caeeb435c8d784bd2eea45e2c15c2451a211f9633f87e4a68701fc0164533a68614cab34c74b2cd160a60da9338aebf1b2c36286bf2bc3501cbaf95e10ea5609e380803b00720b82c12c7012882040c9ff90cc8bd310241fe85e8af371c7c348979b2d9d464630b91912f375e6c30250698222210a792cf2509b241a2bcec3f92f394d162ae9344a40f010c90351d79116475c936522fa42248bc9275823a65e469c8e15821819e507ac0fcfcf0eee3faabc7c66323e2156cbc7581d835208fa0d6c661035a603ac0cd8190875606e3309478b033061421f5817a3c60cfac06d80d23e1605632d843ab02360442d1520d8aca4832c09c0d504be5bbac08c8a1267d59060fa9640b01f155c99f580da44a5c72c05c54d21fd6026346846cb00f033c064824aa64f46bc9935805ada2600e2589720b0030ecc23655eb880657aabffc54f27255ff65898423177d5fee344869516695fe686b93b0afef1984a1b578f905a5e3a26fc51d09bd5fd61fc868d094219c4236856d2936512a121c63d04855fce8ca8c1ea7c75dbc1dc933327c6045c8cc57f18aae438442d93c4afdf135c78f56a5ad4a13b2bf6d1092fd71e4440757e980de))))) (q (q (q (ReplayFast.packedGroup 6 0x1d54389887b114a227c3e3936705420a6c0e24dbf8e76545a6d4cda909ae352a6b0c5d10bae4ffa1e8c73b215e1ce46fe87391c3238dc6b0821d1b7e010c1138dd1044636b410183d105a6456c0ba817f030635e46cb8d291c7a04ac065824508320262857c739029657dc0a190af1bf957de39c95f6ac731e0c926491b92c229140ef891aa49b175c2e893ff249957de70c8e371ac3135c6b054f1844e5832926c7390ba244843c494f11b5a4934a5b54f1a24233bc2e88cfb14a22934a7898750a9e623466d54f1a2421e242e88cfb0da61d8c99d94f0ab0f535c6cb55179be237aca63c4d71aa552de67d987b172951169da87f3ae6657420a5c14b0f061fca926c3591bf9372668e84151c21290e32586430d7637442e885d700da03740e89894833334646f584131bdd052e0a5819914860cac1ad87391bf9290e521806300b6563a521cdc914860664b1c814b0fe61744a80832b065e493448c891b165e2b9c4b79888a49b06640a5827f0e7237426e4c6db0dd20d7493a8dc89b6334446bf82451af5290e47988f12b1d06660cc86e90da61fcc0a594ff148636c451582e130ee0d6c1a18dc4a37344845664a2bb0ee194c3218039030605fcc4694b314562b7ca8b8ac30ab246e45514a2ba966194c3218a2b1bb2374468a86b30882372c20a96b318d937661b7982b1af536c60a587f31b62066437486d31bb259341ad4dd99bb253fc36d86e90686563c18880632ddd3766a7f8dc982961fcc32986550ba20d749ca93a72b1e542452a8937145a26a437a86612fb1370637486d306b605d41704db18d6a37f2521c163033253fc5214dafa43237ca521c6d30dd20b742e8815f24c629ec5c58937172e475cac78b4c945737046ce82451a2d204e6d08dd5057a35522e1c5d1312e1744878889f1b3e444c0df95d1185506660cc87f30c96190cc3c986f0d7506663f981fb03320b162e1944483f71b6c36986b30e7906663f9814b03321acc35c94b683331acc6cb414b8fe61b6c2e986d30c1a052c162873d0a361e1c51581fb08f249340cc881319d649b445487910b49204e3f986d30c1a1b6c39e878703320fa436d86e90ba2175c0e8914900da01c418a95590342531a0ccc1b50db61834369873d07d21fcc35c86f10cc21e1c93688a72456178401a83d30db61ba42e885d30bae07448a48203062a55646d78a430c2633ac409819b033201626d7cdb106de37242f98dae9b6336c42f98dd8a49b1fcc36d86d30c1a0b140fd87870e7a51149265517959a2b0c2a994b2a49b1fcc36d86d30c1a0b140fd86b914561cf4ae594b529ae0dbc59fcd9b0bb6371a0fdca2b0fe61b6c369860d058a1e1c39e864b0c861aeca07813f249a5564c3795cb0c96190c30687f30d7653fc32986e90ba6175ca8b821b03f60a2cc3f80772b52609c49b8b3f142e23c44e481bf135211ec6d35517a96a1834a7582e723ca545aaacc5d30baa13f41df524d8db6183416286d30e7a192c32187f30d76503c09f8a2b0f0e0b9c2e985d700de01d41e283e507be493444b81a130de52d4a8bc21729da535c0998d990086545c6d38da5019a17cc42f55178bb6068c7088e0f019a545a6cccd990bb636da926c5d10bae07446d085db1bfd28ae0a582c529fe17443f986db0da618343c38ce5280628bc515873d0c96190c92686bb04fa2b5444488ab103a55641eb837506e203340cc821727e155663068ddb1c52085cae594eb1bde05f46c6819b03324fc2a01c5d1145a623a926c7f3058a052c37988038db61834369873d0ba21e1c672988108f2174428d85a510c61e349978ad4858b183432187f30c96200c39d832b2a02052caac86f10cc21aec18d926d114e229491587f1249a500cac3893711e206fc6d485e109ae0b12a01c03d2805561ec3e860d0c861fcc32588030f0e1aec18d814b249a3c1c25292212b0d49363258655251e493448d827f11e5561e45387db30fa183432187f30c96200c3c3832b2a02556435d84790636052c783849b01c2035ca6b95872bee065c5948b872bce2b32ac3c1972b0d61f630686430fe6192c40187872ab21aec0a58061093e4884c3e933ea4436234910587d914e20ac3f9864b0c86183440186bb093e12541f1806f0f0e54040a595590cc211e441194d7032e3234b4d8c5eab0f22943f888a7105619845c38c25191a317c14e94af2b0d556630686430fe6192c40186bb029617445168a310f0e33949fa855d11521e44c3e8f07092a127caac587d8ba21fcc24d84a52ab332548848c62a80717442ea83e32ab23c1a930c3e3299549362e88a531461200e19587f302961e1c13e831b1006294e926926c900717445c58ad50dea4cbc455881d31020de2307d32f0952579a0a5c7f30c1a174467e85d31a061844307864b0c861e1c0a58b9706565a8ca01987d0d7649845cb832b19e20b9c0cb944514ae294c6bf8d811a9204bc19388030f3a0a1456f526182ea060c930540f8db61ba42e985d70626225ca07587d8da6052c5cb940306561ba4c37964ca9af535c6bd540386561b4c37485d10bae0b74ae686e90da661f20a5c5d10c1a0ae40a5940329ba625ec498d9ea8070ae43f987870da61b6c39e98992806498c0a282b9280633c48f29896b1331fcc32586430d765114c3b414b8ba20ae43f987870da6183436d85d73136) (ReplayFast.packedGroup 6 0x2e44c35878709aa071c5c881c50db61ba42e886d30f121ae435a873d06b6572c190982704010c865188a59130a23cc378968e840361bc0e286e90da60b8432985d10c86060cc0c988d243238f4c3a98811b8236420e3c14b0402071c6b6836909aa200c19083530f0e2e52190c4d5100608040e3891b0caa192c94786e9038a42bc150814b0ca6174432185d706a629ec5c581d50cd21bc493688a7115648ac40e95f50bba0dd4122838d172a0c8452b82750e6e07ecc0c8055244236c40be8d2486431b6c3698d970e7a290ca0b41c7838a200c48d864b1722135436d85d10c861b4c30681c70e7a146c89087890d7611e4190835317162e1c93688a90f22169c2a99696864344840e3880309aa0a861a98197170d071e26a8b910402200c48d814b038a371415081c706422b9a150c60d038a1b6c3698de529d9071e37481c5215e0d6c712814b1b8a377430681c50db61b4c39e95cb02ea18342e891412b0e35fc6bd8d89145e0f4c15081c7050a4fc2857d827126d37760c98ddd06b638960e2814b0dd21b4c6e282e09bcb572c39e4ddd8db618340e286d30e7a572c32a864b251e07143298643030605fca59988d08865aca6e2c6550c96174c6e2491b9722200c5cb86550c96080426a814b0ba60d4c48d8dc58006485248dc4d51722200c5cb8353038a052c6e083691b89200e5c881c50ba2175c15c880319fa075448d8ade90072e446ee880330d537766ee81c5063a3792401c6db1bba0714369873d0c96190c35d86f505360c74401926d114a1fc4a5795cb1bad200e0e288029bbb0ae40e9860d0e6e1bd414d81c50ba20c746ce8ddd1c4a2b54330926d114e229491587f10bba135c1604e25857206fca5b91a70f0e62026ead83724d935f601c85d70baa0214077802c9adb192c32a827314ae3832573c3691ba929ae118973e8403080426a8d6d06a629ac2e88b2f038a175c0ea891b15cd35b61008b911672174459786f115f65a3c5354b9189aa0d640e28b911baa13540a592fa9a136214b084b91863a290252bc5d30bae087c0fe44d589aa379a520c783172913560e28dd31482295c26a92652b1d13560a581c509aa374c52089372b1d13563748dd30ba61b4c26a4a5782960da2520c0490096295a43dcd671af217cc6b644d585ba0b7c001937314ad08060a5824f09aa0d9c6f385d30bae052c127820109aa0d9c6da81df038a375418e8b9110f60d64681487b8ba6052c2eb824f040213541b38db50ba2077c67b95e510f5246e18e81bf1b3913562e985d70296093c10084d5049e052c2e9891b03be2904ac74a579ad20bb46d9487b983e077c57d41c5a24207123fbc07300ea0cd20e2c7f7038a052c43d807300ea0cd42e885d51ce20e7a3fbc1c50ba217541cf87390296341c2e987f71a06071443d83e307b636ecae593f7078a01bc52b8d61243a103468488231af936ee6dd8e1a9afb35f46c5487ba99607123fbc1c52b9607142e8949b0fed014602883d907ae389a028c0511c6d1fde3c487f710f609f418d85d30ba2294c67b487b838a1ce4325864324c21aea3fbc789038a052c683873927ee1fdc43d8e2524c236ea712c3cb008a052c68387391ac248740e2864b0ca61ba42e886430baa1b4c23c86bb044e532c0398335073e10342208d09225e35f2684c1350b36033450a920290f71e240a58d070e7207146de8dbb10f615cc32586430e721e240e28dbd0d76089c0a58d071b76532c039833510f615341e580451ac248741c686e90ba21b4c2068d091afa05f4c224d098b36033450a8d089b7b17442ea94c29b7738bc2f98dba90f735840a58d070e72192c37486430da611e435d822710f6166c6be814702fa611419a4d7d9afa17cc6cb487b838a17442ea887b1a3f10341cf487b8ad2317a3fbc7f7038a00f42e885d529960e7c1f18e1b10f615a40e294cb07c6386c2ea85d1073e00f43fb887b086a347c064854d081a35846d280330296341c6dc80430e7238941ec921d071a3424037859b1046362a684c6f319ca332c245933f097620dc452879b107a04c4270487b9c3e1654c4692228fef071403094ca8e2701cca6546158bae17440e844d586da36d21e8c6610de2560499f41c5838a0f4416894dc87a30714926831b0296174426a8a3117be0f4407f82d317160a6c3c1878719fa3394a0186f50fee0b021e8c73b0296174426a8bdf0ba633dc5178d070e724874a7681c507a244846728da91b7a42bc6848d5b09b613642678e310ec633f49fa8615114a21ec9b387c705361c4a857c4d709a214846ae93f1033605f46a44dbd9b52355c70984d3026238549f8819b02fa36226d4c3d307b2384a389c7131b5254346a6cdbd09ae3532389cda32a1a36da26ac3d10296341c6cc871309aa17cc2e9924d224233ac0e287831a0615740b898749a0f174c2eb94968e2749343c386e70e7249340e283d12c72013418d864b0ca6190c3898d0726de36fc0be94d7215e0f7435d827d032e294c67850af8ba617541df857f077936fe683988d30ea285c2ae8a549a0f15cc90c98748e27194c32185d30baa60641ee848f0779135670785db1b4907166df94e30389132e6f58d9f1b660f4c2ed950d05435df430a41c5a49a1e0c39d83d1029617442e98deb07a6341c6cf8df10422176c26584d509a233dc5ef8cfd0c2a)) (q (ReplayFast.packedGroup 6 0x1104688839b00f6105404a83e50f52363c41c859509091ed636d86e70eee16342c885af0a291eb60b68d828b4f17442ea839e89c71984378924a89ab1744a4d43c59c56112471042098de21984bc24139809203d43e34005878a001409c85b11c2d001670989611b12138c70a81390b2600146ab85d30baa38442e483d5019a048c0b38d391a3a3724ab387a91072121422384490412383c26a8d6a89c704e42d58e16827300146ab8139030637aa09cc0051aae138c07681390f5a0f144c280391c2a62343da44e38f5a0f144c286db0ca61b9c32186d31ad6145427185a71c2a28ac3b292190876450ca694a2b800a05a46ab49858db61b9c024804d0a290f163d68e1709f235ac1e28961800a057c6ab47b58072190c8bd810730760c5c90c47ad800a355ca928d6b02be0f12271c00509c6355a2d3c0051aae00e4c4644e382ee0f161048d8885bf1ae4a0e4209800a355c0c481231a71078e1ee94d88247011c6be4005800a169c6eb8213041e0822002c1230b4e375c09780051ad603a416f810109c6078a16fc5a71bae17442eb82b91485078e07480411c22169c6eb812f0062174c2ea87ad0f661ed43ce83c529d60f2470783bf09ca044c17382ed14ae36da002c1231c22169c6eb812f006201244b08b3f0f66078c0028d39007e1e643d182df1b460af408080e70f8e3474ab38dc9130a37aa3e3c5d70baa00dc9a142df824638440f1803112c2169c6eb812f000a34e401f87990f462cfc3d9804901fe1ba42eb85d50da600ec57382b905be0404073802d00fe34745159566800b01240028da30076540a002cb3f0f662e446e381231c22078c4b080490b4e375c0978031057a0404002800d2a061e6401b87c71a3a09140e04b918092169c6eb812f30de368c15e810101ce540c03295a730fe04620f1c5a71bae02ec06780c3019203346e38d391a3a36240f1807d1b6e097c0584b3f8246138c59f4b438436097c86f4b3f824638444b085a71bae04bc01886db0da61e740228e0f167e0f7c1f0873c967f00c40918e1112c2169c6eb812f0f3a00fc69c80451c1e174c2ea83bd08ce385a4b0c3c507aa0f244b08e1295cf17442eb81d494870af40ea8da2824737ac52185a71bae174c2eb836f1bfe371c35c88971b6e048c127828e95af111c1d445a79bd605c470a84d30b4d290e0b18d88945f09849794a2b9b9226160b88e1489c7384406180c9019a34e468e84e31b1120062e381a08b4f1cec70945098d7253c226ac509078508266d1986f1b8d078e0f184d506361b6c36982090e79135618d86db0da6052439e41e381be048c12782290d6a0a52091c1e3024604cc09b8d891c2608262e291e483c7169c0f184d5041261bc0218da329da068c97341e383c60b9c17693731ad513562e885d3078a135470c94eb1b520f3407186b90b82383c89b8e1683c70c6cc37880105da35ac6ab8da303461b4c09794e50412010c36d85a7130a1e5c3e781e3064238642f98e0f14560f7c39e4a2b8ba617541df85091c2d26162e885d3078a261426a8e18930b0f146d483cd12c3556470748019aae04bc1048da303460af40f087cf10020c9a48dc0e9253d169e2d38dc712c234e40618e111236362405d85c70d723f224b0c91b1b1237fc130943d0f0e0a3a48dc0bf019a37fc69c8e1104c21ae414745c384c24f9a2d3c0cb018e362468e81791bd5138e3298643310e015226ac2290d6a189a265d0d123290a8605f80cb1a65071e33e8ad6838b011c025827a830b35441b78d4e8297052c2e881c717be132c5f581850c1a0a8493688a7245657d40da8961038a1ba43698a8f06424ed45f48b4305c205d451544cb838e052c3c18be886431ad468442a1830a052c0e385d117be071437485d70da62a3cc1982dd246a2d0a0c2c14b038e0c845f487870f062f5c5f581850542052c0e3895f12c2563c0a581c717d617445ef86610de21d64455881d11521e4436d81c50da6174c5f2873d0a362fa430885a72b965414100986f151e170c26541858296071c2e88bdf17d21e0c5f5878717ae1b6c0e286d30e7a146c93688a911561e4440e82a10b4e06140c9986f02e252ca150c14b12be258415041858296071c26a8b430ba22f7c1908be90db60714369873d0a361e1c5eb878317d649b44548791115620742d3819309c61ae4a5995cb030a2a3ca5a8dd9167d138e0a581c70ba22f7c5f486db038a1b4c39e851b24da229441e88a72456192c32986430d7609f452995cb3032138c5d545a78c96190c2d396b706e913560a581c706422fa43c187870db60714369873d2b96071437486d305c2052c4b085d117be194c321818302fe110c6df43218296071c2e88bdf1c1a0c845f58a8f1bfa13546d681bf06b22d0a26ac5d10bae61bc0ea83551b8a0d9a190c14b038e17445ef86610de237f493688a7245657d42ee81b50642052c2e88bdf038a1ba436994bf223e2d0a190c38d0296194c321818302fe38f4694844308322eaa150c553311a2f320e3cb91038e1e1cc3542018ba6175c10d81fc838f13541008321038e0c7415041c78642174426a8b91038e0804c37827d038a0dc46ce8817054262043c6926d31250c8626a81c7040217445c886db038a1b4c3c486b50e7a0d4c13e8375102e1e34190831d1b02200e0a491e486432e5c9368b8a8403) (q (ReplayFast.packedGroup 6 0xa7c9d9407980fa002c03c91ce8207174c2ea827880f301f422e800b017601e204cc3eb0d6d01e605882611c11002e06582a1027203346e594cd1b9d001635984b280030014ae5800507ce0004005820b15ce026403c8001001608445738d0705fa54046d0407980f253846b381891a6201446da40798f5a53843d6986f2439002e000820315ce17442eb81d10015014606a8a2e8017487468382fd1c190006081816b0002135470e800b013200140818dbd1c4e033471b80510ba21754a7c8d5b00621f143d28837073e103421a84851a46111c03c400b800a040c6de809902e253ca000c0990002066c04c800115ce00140818dbd00a2135438981350ba217540bc80310f3201643d18827073e00140818dbd09aa02642cd8e1b29be164c01e86db0dce103421a8d21012a559c29d800b1a7e011ca81851d0a2a2b5c2c44179813200042cd8005020636f42be4001800a17442ea8d1f000a040c6de80990ba2175430a8103000a36f40288ae709aa1c4c04c813506360004308817900b220e46de816b09163562308c6110009000608180051b7a014457384d50002111c3898099026a17442ea80310f3201643d1883900f2539c0028dbd0916348203cc103000a0254ab38079299601bc05981711a6d00063898099026a0c6c0028dbd007a17442ea94cb073e018421a94e902f21e6402c87a31072121470d8d21012a559c0008d3f09ce540c6b74179806200cc01781791a191c4e17187ad29a91856a7394e88c2317442ea94e68afb05ac6ac44d589aa00120d6c5d10ba607ec31341799a26538c68b4103800a17442ea9555000a498408141398196031468a410381320014a6880511456185408187810afa04e46a08d2f0f8e04d4019821100b220e469f85d10baa0e7c206848a82730264002803d0ba2190c2eb85d5027204d4a7c81271ae203b4024802d2ec60e7a09cc57d0132064c0d685c9000a28ac30a81030f022b9c028803d0db6192c32986e70272487410882150096341c6cd988d29960c0c03783db052e11c428a81788273001451586150c2200fc04c87990f460624389813905fe346c700956b1c091c4e6b78d732ad6343c0b68d688c231c4c0b387a88afb02640818ae71a8e06246bc82ff1c1906b604c81030f022b9c0028a2b0c2a0144a68857d035a351c71b8dad1ba200fc09a8033041a1e7442785231c1a062427293f31af106b632586430afa1aec0028a2b0c2a040c04c878100a2534401e86530ba2174c5068a0f311a532c1ed84711912339c6708a090c2221ec5218da527ae0c5c0d64a4388920e9cc458d4090f7386c71383a7311515f62be8005299605b4c39457d800a28ac081809929a200f432586530afa174c024804b009a281c4c293f710f6273c2738dec8afb6234a65806f07b60a5c238877d0b1a37e2171c045008636e2081c005007a1354023988d299601bc08182e30af9169eaef8cc88afb011c36d864b0ca61b9ca8192d10a2a5622171c103000a135402394cb00de00f4c468a2b0c2a1dec3be8297035b0264a6885d119c2331c0d68cec8207026400281930db6194c2e886430baa1724081814b0afa61c2081c7850ba6040c171878719fd0b8e08187870ba2174c6798005008e532c0378a2b09aa040c3c38297007a623430a85d319aa06b6378809929a2606c2ab81ad1c5238c470f8dab1b9a04d401982112245040e8ca88b10f1a040c3c385d1273a4fb2081c005232a22d49158a2b008e1e1401e86150ca61ba432185d70baa1b4c52185a708825d8c0168b3f020605b41714b3f8f0e2e4c8778ada8b4f169c0024a438f0a1e1c2e88cf88afb1ddc2be9410945701d4a6547c7808a135469d47a9806600bc6894781819a53ea389c0310066352a0bcc7810b210266002809902f21ea4069864b0ca6174438994cb29360f8cc3994112a9211b23d4c0990b7e00143d48179813205e400287c70b7e28aa3e3c7c70b6a350a3e3c713034217442ea806f0f8d02660bc80050ba21754696955524c2048c04c49618efa0da204cc09901aa28bc6c240999b1a290c68880c91a92365c1eb89611af60844023803d0c96190c35d8db111ce540c6b181250ba2175468f8098948717542e8839f086a572c6c88d4909a6363a4b0cd61167d225e115914c8f8f0e6c329864301c2521a3d4c0d31b0e532a0bcc0050ba605e422391550f52532c1f183c50b6a28ac00247a98ba6111c8aa8d8b089225820bcc0050ba21ea40bc949b1b1505e60029261000a13543e381791bd91f1e52185a68f5300143d4896124c2225c0b981770f8d225e1f392611c5e0f341d18e011ab2194c32580a108e21ba42e985d70da62e4444b8dbb1a12376cc378da705c20af45b34d098ba626fc06f8d59007a17442ea889507ca389c1cf84d31c5215b44114b91806238bc01f80a11b9653d410a95cb1c4e04c43cd87a50ba21754269839f1c52103421a95671a412cfeae58ae78db61b4c39e4a578276068235bc5d10ba61ada4b0d2611b191ade35b92ae8f5b0c0c68347a9800a0f243d689611b22030c2e885d5073e103421a8d1100f602543d48839090d25863d6800508f217442ea8961073e290e3e3856d14575fa4a65496182f605e46f947ad88f20f24002854d0f5a05843e3c6530ba2190c2ea98708f5b1eb42a680c308f2194c2e886430baa) (ReplayFast.packedGroup 6 0xe44c1c83f10cfa090c4414445a77e004a177c01305de23ac37988e711ca1114271868f11aa238cc0d97e130b623341dc88d0888b071c0099237118a0bbc47586f32bc6055c46342ef8e9e21ea0e3c0130e82071c2e586f7088a1adc46488c111d6213c462870f053615ac46a84bb2c020bbc45881d9232a232a427c44511ca111446488eb0d6e071c37b85cb0026213c92a88b111c61c2c46c93a7118d2366460829d2c0215ac46a48c9838e111435b854d267e22943fd889f21ae239400988c1109e2314c2c84e303b2232a427c8d900251ade22281c70dee004c0328039007a019c42786610d6e2324460839130721584b8e8f37113e0af486b904f066a236692a919511c5232601b803d11925b749349509119a23641fe97d711a921ee26788e4909f111426786b7888a2392267c78311d511160e38013006e00f435b81bf088a133c92a8783109e21ec51d9195116a22c4b97922b230e25ec99c89a102ae5b7493489f7138a5b44508487ba4aa06fc00990f13072227c8d790d7232a265443d969f13d5213e00986650dee1534427919514764e9c5f982312ec1213e458972f0f1a4fbc9d3897a899f071c35b8445037e1bdc2e58065006e00f40338335099e237449e96dd128621ec4a5981b109d2376c1c884f8f06256a267c0130e8200e401d803d099d111635b81c700c6019c14b8444899f1c3c18e91f51e22133c7fa4445837e1bdc009844512ae4ff444090d70fdd111642793ef148e004c2228a35232a5cbcb698972888b108c30693b510da444cae88973046e0d74222484f837e1bdc00988a7114a227c91587f121ae4ed49fe860d109d1ade49786b70f0624ca35bc1c70dee004c997889f21ae24bc35b888112391ade0099255232a24b20e3c03d038e249c2f3892e838f1adc46e86fb002600ec01e826d0bce1bfc2f685ef0c32197c47188eb038e1c2c98e46b78d6e26064c08a270f06288a4d4d3bb25712606136895e8d6f00ec01e86b713021bfc28bc5ef0cea145a4c0c6b71445145e28b856113311ade878889f21ae004c01e85e71302254492a86b68a2f1d3c009803b007a19e437f85ed0c32145a4cdd383244a43ba4c8c23122392606009866921e21bd4452924b0ff6287cc2c81d924d5257e01e8a270bce291a473c03d11ba179c47248df9102004a465c8e524d6238a43dc037007a0ff42b49506909f255c21191951469097612e8314906f135c85147c584ee457413847ad80824b5a3c0c2ad235607dc39390d48d6f465450f45fd8bfa110a30ac5cb242d0eee32f86612d8a288a009c61500ca018c35b877f034201a43be877b0f020eec3e28837002616042c1877709661eb241bc7c50aba1df441b93f511521e440cb8b3113b120de03280150232135428d87c78aba5f223e2c77b0efa291a1ddc06500c6068400c806921860d8cb8d80130b060eec25987ad0f5227123d6c06900320eecbe389af0f53065c93b47818efe282a389d4ab0a611ade3be877f14160194031877f03421dec3be8039007a1adc4e089f1148e065c8ec92ed13b2161478784d71fb91ade01d803d13e2291c379981b2fae288c32f93a28d533f6c7f38f0c8c2b17fc2e1893714aa23c430a8a2d0d5227ec0df815713021aae14e82312b8249ba354c8f1037e19a437d8037007a155c3ac88a7113e48ac8d7939b13521aa450b96d113925b7452646a98ada49a45264615807a179c52645c3a46e257c2ff85c314a9184693f8fec8bff1e0c52645fd87f212ca2e1c6f311e25a3c92f89808b5b0d5492e457d82663c6226ac7210f6d12be1d39168891722949f744858cc219a446e401380c6004c2c180b288d319a453544638b96220c3eb928c87cf19d437f96c485431ca438082a52cd109e61c890ee84db1c0cbca4201a48657420cdc7690fd24e920bcc04b008e196c327827a81a3010c01f8f571d3e034410083e71caa05e4338867522923d4c0cd826d1eb505e6068942302f219b413c82a11ef6010c7ab80d102f219b48a48f5307ce395420988cb132209142ed8f5b0d563e02150c0431eae03440bc866d22923d4c1f38e5528460f7435886a92f063d6c7c08f73048a176c46f4179807e3a7ca1182a11ef6035c0bc42a187ce3954a11899b05420f9c72a94231336104ca098f7287cf00fc74f820129ed0a861ee83db1ef6104c7b942799ee6099e1ed97828403010c7ab803f04023a7a068c03f1d3e010c7ab80d1040309ac7b540d1807e3a7c10080d701a2395406a8f5b00da010c7ab942304ce07fca2685ff0bfa3d4c35d826d848a239a133c03f1d3e08040698f4f01aa3d6c0218f571ed60bf41b78f5e840300fc74f80431eae508c6bb8d750402099c23490da84cf02d40128023010e02248a596870779080601f8e9f00863d5ca118d771aea099c13684630165066e10d983c82f30f7422c84ae82074284224909c813337c4000809909a2357204cc4d7000101e6000838d0bb63664a5a82ed1ac9002e03c80c5001602fc68594e91a360984ae78d2680f3033403c800b0f0202ec2e18e0080f301e400580990a122b9a03cc0bf00f2040c69d8001001602646a385d70ba2573469785db006e02ec2e983e9033634ac0bc8d310be628848fc940f1a6a0bb45ec419b817e01e42d68d4282f3012c10091f9281d040e05f80790206115c6a141398e1e)))) (q (q (ReplayFast.packedGroup 6 0x134024871b0a2a237c46e88e5072523760108061131a0e644738a130ac223741c88a030bce283a473c02100c20e644c6805d00b6006c023804900be239c904839111ba027c47581891dae105472148eb9c9e10547b748df80ba016c0268021008e017c03088df11ca26341cc88e724120e440d08fd51fae112475348e78e6e4b52472c6fd0cee5c04471c16d2d85237e46383938726284a46ec04d008e427c76c844921350e4e0ab88db2e260e4a463c8c711962312463c8d1008e012474f804d1dc2017403092c3139e14ac2738eea915b163445688c713ce26dc46cd1a911ab22c48c3910091a301340248189119b3ddc2248f7a9197017402d81a0918f017402d81a1118e26d4464c1971189231e0cb854f1fd52316026804711833f9475784491fc122fe2ca8fe4915b163450d89fd1396153c441c04d008e25aa439c87f10e647c23f0c26525410c2618486ec85c31c0417046b781a6208a285c13d2a2a070c08c811f0a1650ba31dc01322ae46d2307c44308820f8c06b84b288971a0c25e83f3281213a42ca844a840f081c020812b07b2507a2ffc0d525e602cc1fc82648b8700bc064879e8b5b00bc05e8796875300bc3cd87970f4a2024ab383a9081a0dec1cc4485865a4fea23ac71d0e7910b639787350f710b7e1f482de881f00c40178e4887771de4135911486ab094480842ef80261b948f591b6852b04f498197ac80cf0d548664065868603d418c406386ba1a3c11b8272807b1a54ac2962b292a588201dc66d0c4210b201cd08d1cf6104c84240378de6155ca3b4017804a0ffcbb194bd0885004e0318013007600f400b8037121211d4336890e806f0bbc009801711f20a5447b80390de25a3c45f4017806e005c03280390466018c38083bb0b5a4fb200bc01705de231a00bc2ef002e25cc01bc77d006d005e242822f04fe00e40318013002e019c2d6926d144648dc0fc8951081e1ada2d6c063113e22ac889881d067e0dc414c831b304d1216242803b007a018c23a866d05de25ca242c03b007a018c23a866d04fe00e433484852d1e1d4c4ab88ab054a2074a629826890b00ec01e80630e0217b430684750cda1b0419c880d246e186443b8957115a28d201bc063006e170a177d25f00c5094e453875a8073018c380803900764904177825312f60a544ad80670026005c0fc8915081e28ec9358a4685df094c009923b12290a5691b806280d30c6c9f2406380c600dc0348a4c80c7018c034806580265204472406385de1dfc129801300c601a4033829500ca28440d081971f4a3e72177c77f090a1bd40348a0b05de01a4505801300c6019c14a848500ca00e401d81a1032e3bf415e8f8285df0dc4529881727f20bba242c92f00d300dc034877d126d01a6129803700d21df452a4069807a179c01b801300ca018c03380690efa24648ff88f10dea183a231c3f10aa24752207c233247109b637c939e84a71dec01b85fe8207040c76d40378026018c0338253052a121413688830d0a1d0401b803b007a288c31d89730b5a24bc472822f0cca06fca408e671fe63fc423187630ec2103c1f68443133118ee242826d04a6288c441863b125e1e54472463b84a6220c34292370c762392267c415205d12162428a4704a7121444187e1099e08bc342827f11821db445a916304a61e0c0ec893324d648dc51d81df12b523063f084850e1e1e0c922895a8fc3133c4418685090a230438587831476257c93595e703b21f5c3f0922c9183220c26784850eda22d43ed95e70f06257a267c485099d220e0098485122a1e0c487487b8d12616a403c233100d18563799478890b1854242887b0026019c00b81f9007a179c935895109c6254a43dc013006e00f42f3923710f6227c86b93ad121223d48d488ff2dba23f41f388be90f700f42f3878724da4fd44ff46158026243c3429319090a255c91b892f21e22392242c013090a243c342870f0de65bcc4724485890a1bcc0098067002e0b9c0fc926b121619f438796f3117d121630a803d233e22c43c6971d0bce21ec01e85e70de60ff4a84854d090a1d6243dd26d131d213e0ef98588d6f00f42f3926b143d185638786f300264efc48186852de6235228bc29b0c2911168d58b8c87cf0e442b0899a85df288c1f38998838f227c00cd1132ff1005638789908027004c37b86f31301004e1778019088a0bbc00c8299038e0a9c00a81c70f0648dc00985170c775d2c4ab44458532071c1538015246e004c341867d0a2e610c222894912ae250c8ef89528a2f0a9c3c18972888b004c121d21123c622e44404015802a071c91b801312b625ecba598430d0619f44ef8a47138a477c51d401985de00540e3870100265c2c00c870f24be0d644bd82310c765d2c14f911d0cfa610c25d8a3b13be4e244fb4019838e48dc1ac895a802b071c91b932f113e005400c824302ae24e2121d11321ae4ec40094019a65e227c86b88de802b090c33481c7246e1c0400980150032252c387968f2de6492c4b489f10d0627ac3a682a71366174c38c86ed23be1322121d32f088a227c8d7866900265f842ab92ad048627444dc924b1446477c50f4445838e1c0401d803d0bce145a121d32f113e229c41581c7246e11144ab81c7246e155c8d78013255a250cbf089490b9619a43a08037007a5b748ef893d12a6) (ReplayFast.packedGroup 6 0x1da4c7c685112525ee0af897a899f263c2679035082640c2267c419099d263e7368e6b082239a24c3c4131ca525ee0b1898701be038406993ab12f61df41b68369069a496c13a91492dca000a4c3c77d02c64eac1b4891d0f0e208a4c0d01f203a112475e497b8d165af24b9c7492e2921d63f288752529212637386dd0dc61b5442446318c6218dc98d49698d061c343b491071a01258e344919092bf1d0c996495b854e4e624abc033240d254e331969a92a31bdcc0d494b804e60924a4c6f52ea923e632c88f892871d349a441ad87d606b249fc6f5057d24f62eb9852927315fcba149378dee5f92499c7012261019e38080668f030d743c04205840a558a26ac58109a924be2ea9830925b1304ba849278b063e9a194c70106512476380931492331c049a549158e025102487c70128a50b7638082dc81a30104068490b8b02462a484c67128d5173e37b85ce92071c04b1848ff8de6437247cc64925f123de346958c91e31be4a6d48e78dea570a467c66d2b7d128e3a584a2910759ec81548258ca6571a3ddc55d26551ec61c195548ee30c0c97744db8f1a43e414e87b10c620cfa1bec70d2bc103e618c831101f257f20d2c0132b1d056e009815b0c9e100c8c24113808e01340d2846f03ce0df4089858b080611c4ad4868d0d26283c48989dd286a1dc445988b1107a43e43c684db1492055c18b89771262574447444db8aba1bcc962899d08760e34bf1441782ae307a089c883082e06941be811321fe262c023804d03ce012c26d87af13f24c0444f90d7232a22044f695bd1299136e87f98688227220c2a781a521fe007400d815d034a105c441837d008e01340f3805d00b61ebc26d81a10225136e26d932513491ebe37e917289b7012c387870b127e56f44cb4113804201841cc88ff09ca01342238049119e065c7f18fdf1e9a059caa28f0d104a209c07481250f5e1eec08081130976136c9b648cf91fe065c7f184131cc522b69dd91d49107105c0d290ff06fa279c4c68a0f0d1a220c50388858e1619f48c048838e4a5a3220bc417034a013402383f908e21a4cad491c521fe0df44fa8913286a1f543b8483186ae529a3ead6cb1161105e0d2804d008e0fe4238869303ce10ecad490ff06fa0084030841713ce241c5038771116243e41ce85570dfe284c3b283572cda25b2280c54f0aba27e220bc1a5238a43fc2a789f486fb06941be868d14a10df6023804d034a079c23883f9080626b44fe837d25ee29621e3c5e714a10df61be83ad8dfa1d921bec01d00360d5c0ae41e78c82191c23841a5834a0df40f389ac86fb069445688e514b20e4c0d289cb06fa23c21c9c55d14350df60d2804d1396294443d8a45115a012c0238883082e163c47388f51dbe3ae439b85f31ddd079e4e58a1b08f6156c47841a5872623dc46788ad004201840f381a507fa23e41e383ad0a020df41ce843b0aba19c4524437d808e0df2280c39311ee079c45688cf034a23e41fe802100c216648d488b10f1a1f5433885008fab292499f8a24875b105c2cc83ac878f05840ab96c30ce22924512897723ae23a21d6c04d008e012474a84491e9106961c988f703ce06941d683c7082f013402380491d3a3dd21e3c3c713390eb60d2839311ee26741d683c78f0615744d243ad80ba016c02388e70342065c756437d91ce3ab20f3c061119e00841be839b11ee079c1c988f1235222dc3c883ad09a25e1a1d6c05d00b601247b7818912150df60f388f711e2233c010804900c20df426c839d08723dbc0b081891fad0df601080612b220134023804902ce058477c81891d19079e4678021008e01840f3839d1dad079e02388f711e20e340f3843902ce136474841e7808e0e4c47b8ee70b1e069434188ad235222d445b88330f22113431e81e72222055c4b141e7809a12fc024893f0e52145428d9786834b0e4c47b8683119e1d04026804b0042011c030840d08f60fbc1cd88f112064a147738edd1d6e34f476b88311066163c20b837d078e221445a84e5034a4ddc9d69195075a1f540f3490388f6012448188cb032e3d2a481c47b11e2103402e805b031224244818419121706847eb490980b6006c04f490380ba016c0d08e5e91e3011c02488f091ef233c1c9802100c226ec47b89c711f2261c1cd855b00ba016c48181a111fd240e1c889ba91ff011c0248fdb1db206247b848fd9cc63f8c2098fda91f322b4010806107fa19dc28048f791ee22c43c697f691ef013444093ad232a26fc4a38fb5120123c67bc8ee511cf017402d804d03426182467c8f111ce23dc4b29713119d23de1c988e70aba017402d81a1009a011c0cb8fdf30be3ab2473c8ad02ae239a478c1571159239e1c988e711be174445689c700ba016c02680470342065c46292770b1e0a841b448e78726239c2e888ad11e2529c37f88f7149123d6026804911e923de49a87410e96017402d804d00960074023804924d628f40d085cd0e1646540cb88b1116e23143c8858f097e1c6c28a86ed020e146c14c8e8d0df61684266888e91e3239c478801f00be1e240e7803a91e30e4c456835711ee23c43c1893091ef017402d804d009214bc0d08197118a163c47ac4bf11b923c614e94bb2351239e4e388c78f06270a1c9c8ad136e231c1c9858e91bf19cc18b48dd8e3614521c9c4bf118e)) (q (ReplayFast.packedGroup 6 0xfe434984709a4f1d9c223858d24f13496024804b012d348e00c8d1f90c2168268ec693167d346eb70833e9a2f099cb8683a09a2b1bdc8f3482d8356075224cd7a1072220b2249c499092601da688c6470c82011c02684769a1f1bdc37d8b8a9a1b41b479484d720f5342e2ed8aa897234f0461041c58c9219040e24b3f8e321864bd14ad5805200ac15b4ad38bb60f4c9f84ad184d24a2c32e4ac58d1a5262558c6770ae21eba554cad1167e2b546858ac517222ac455488b10f1a1e0c9fa8ad29a171e1c5684d098de6071c3aa4d0790b61012679c2a903a1319637995e2959f02e405b802300da07e2554d1a9232a2aa456791df15a12fce152871d06564e84c2093aa97232b443c18b908d9b1bec3664bd9880e287a5d9d3f511562074b6b48a18b4622843ad4b91af8e2b4a5b3c4bb22052cfe3be8ad0965701ac19a4b1b854a0cac1704879836a0c6c16e480987224b1c99c47818e1e0a7cafd9407113e1d6a309c6fb053a610a1d5c57713d5079634a823706ba07dc3c09609010a09ea007c5f30c2621e440487cf0756003c0f24b1380e64d5a115c22504560b82574c66728aa4b3a56bcb1b178e4e9c60f4a6b8fd2222252ac6172e51294e3b490fb25c52936394872722c1291e1c1839c8f3b00bc063879c927349644404117897e15fc08b89388c6718d431997369477551c08d4a3384fe2c02516c04b034e27120adc23706ba05e40ad4a2b8ba21bfc37649b3a63e1012488d70508092436202876d0ede216c9e348ad854a0b7241ac031025a032c3cb481b828a553231fc16f21fd088611082dc889710144258835074e112a31cc70f080a216c3a0854f097614d431a86390c6f1da429bd7b51161101645b876d116e1dbc2a7863f0d0618dc38786c7103614dc2c98767080a203c29688ad1766163419f909706ba3002456c81b0a6e1c3c2bc86350c7e164c45b91950ece206c29b94350d061a14386870f0f0222b4516463f8b2622dc8ca8767103614dca1a87190cf65a3434186850c6e1c3438786c70d7a174c4078b35162224444868ae916121d1c37e83b9276e60fc30c8b2b067e28b45199469098618fc4d986771601206e45b88a90aa64f0a22cc3dd08b2564a29bc5370f0622dc51d4537948e28ac3c188b7232a206c5998c1f0eda1dbc44086c50e1218d45f1835d055a065c29b837310ba0c6c3e1930a947746a43b6876f11021c3451d4a47916e4eb2521cb49152e4ed46134a3f8a3613a251dc6850c365ff48ef976924aa2ed251ad7b10c5250da516ca2f15ed10160b88a2b116e28b48d4876d0ede220438686290d0a5f6c2028a3518222be460191ab174528d651a8a398f062bda51ac783145f30045d091ab181d101634285930a5a28bc202957d0f0615e2202c4050f062c22519c23b047a1d345888ae90dfa26849de44058f062c4457480eb080928be34285d30ae628bcbb48b1323be2cd2517c74d274e08dc5da920517cd28b645b91951456307c3a685930a5a1d9c3b786290d0650d43c185732fb64a0451e8c99046e06949024a2b916e203c9d788b70edd289e10c967e94470414170461d8106027a0f7c1ef0c3a5be250ec229043648c2506c3eb0969101639386932d1a56f41dc93b703ea087c08b89a1080a4ccc23b83eb01ae3cec03b4117a76e56f410f81f507721c9c349968d141a143cbb78117027e26440098476857f1be40df97932d7e0afa502c89f222659b24f4d16108e1272633686210d7526f63a197a4885f10bc04d8a0893271cb42ac492ba01a41fa470d78b0b9122f61118334907f1da445890f90f1a20a63aa86c121d51fd60198031117913ae08884eb22491566079961a883f107c4f48559147215ac3fa892b062e19bc51947f5905228fc20f89e902ae307c3fa88e0905315643bd8a388feb08c414e802f006600c4ae8880d10161f6c3f8824d05861af4a03441f8ab228e420f854f0f0a281220fc41f183e20a4495829d006600c425d86fb103e1fd41614703805e00d40188e7d02fe3cda20fc55914720d5c017803511c220a449584bb0df6207c41f922b105643bc50e87032676264c1f8866b083d20b641690ee905323842ac8a391ce2264c3358559147200bc01a8e7113260fc420f96911051156647086690ab226f4017803327de229c3ed824d0462307c0ab861513d122f641e87f1103e1b2c1614559805e00d44e489930cce22f42ac89e884a720ac12948bd9392264c333802f006600d437988bd0eb2229c41587db083e18f451349c9939219a447049c98de6288c519868d006a00044e489e9227608b401780330eb2229c3ed8a27849a2382511c9c9117a27a24e4c6f30aae12ec40f883d2d0922f62a6874b146622f42b0855d1326281433896472bd62724a7b45598ab20fc43ad9177083d004e00991fc9443004cc46496f802625ba50fc0132d55285e00995609423004c6324a0d80264f8a505c01327192826009918293ff004cb3049fb802657ba382c0130e0927de00996b893e3004cb1349eb802657ca4efc0132c312766009900893a3004c7b1449d802612724e4c0132cbd271600995f0894f004c25349c1802656ca4ddc0132b3126e600994a49367004ca0049af80264f3a4d0c013252d266e00992989333004c837499580263c1a44ac013112926460099198805b004c01640778026) (q (ReplayFast.packedGroup 6 0x3bbe87d93d89ddb19845544ee7af8a308276fc6830cd608c4ae8940b23c61b0c9534edd82e243fa76cd27121dd3b5e31095a312dd3af65fe8a951d7319a430a4eb7984220446634ea78aba4b22750c54f19b1099606a929304c93a5674a84409d3b0fe4c0c4e9b9d222f641ad4e9587f65642749c46f09fa3a2a748c4bf26dd3a3625f83fd26dd098e07d82b684b30964131865c9d173fac7bf81891dd93a1ec0c85729cff4d043ad4e7d8c8a195c21f4e5b85420d6a6ecc74b2cd236b66a59316813700041c6941b19e612aa00bc09b002d03e637580f88afb04b42be4d698a9e35a26b1c55310d11fd637d87f492970d4c4a54d259b5a396a50fc7231bb110062008d62925b0fecb92463b8d1a5e7216fc5c105bd0ea6200892c817b02f41d4450d9a4a18ea103c033040d06be0ab835a811b12fc38d95ed2586152c50f808d0ca61d2c29387370e661e243dc8e57142206bcbcb850c9cf3158462f44ef89de395a737d46d2f5939b633b878883d707ac18a4dd7808a00fc76f48419082375a713c7471c4d1936326865708ed39aea4d95651cd307341ad45018a02284c2ab89e69ccf0f94ab846cf8d9e5bc272ec46f2492396e329864b08e5395e3a693909cab05b42fe4e539cb609147c34e4f9eee3e042f98f569c9b0d643c44e4b8cb606cc4c84e379c6e42dc7458413214537ae6f5904a84d30e34000826f04d2109a724c5d50ba6194c32597c291fb04cc0938f5e819b033447e4e459cde105420c904c9c6f38dc73f84111d0d38de20a8419214134de320864904e5033671b8d36817f033405f8ee69a5334a44f44e43825a3c6a720c2db03ad27a61fc914513d210e26c2cd851fdd38fe25d87129b3b32641f98cd69b1336246ce4e3b87d210e271bc4150822397271acd470bca1972717c26b25c138b62a296029c570e0c2644dd79bae5592714c3f92b5136260658d8888cb1194c284e2786b2156206dc0db0c39389625e8712859b0b3498b4ae98aa62ba2710c5c10a55387e20183f90ae501fe03f809e9c3b05c470dcec91f853866ae58e129acb28842a38d649c2f14ec2b94e1580561322709c6430ca610ea679c6430ca6110a16dd14719e60b6a708c0ed2ec90d561aa902a9acb05542a28d650dd936360208d8c9c1f0f94b114e0d85520b82700c3e5070655926ffd5ed060d220e44190489bf7446ca0b4ded9bda192c1a187789bdb1d249c8435586aa3b426d6d4c904f5368e6d18dac9bd740b41b78fd09bcb06a40ea4dddaa6254b40ae4ddb8d3209d26ecc35f234106beb6781af09ea50826ebcdbb2a5e28aa6dbcdb71e01374681e8f23057a3fea6e3cdc71e1136fe6df8f149b8f3eb415e8f8a8f57008c6e345fb839e17ec3d54dcd83123b326c6c0451b1936b66d68ef302523bfa6e5c7d12c1936166c28ef09b7300c4019802f1c950c1e0129644835f595489a81af060e0ada6d8d5871b622aa2107cdb9041e085c8034dc9847e371e013815c9b8b1924c0a48418baa210243ec16d10f937062378401077d21f66db887c9b7f0dbc78b4da3825a368a6ded59b005936ee41681d50f57175c37645ad86c6025a055c5ad0f5602aa6dccff7042241626dbcfa9057a3e126dacdb51e3a08447884db5841e085c7894a5781a6295a2beca3b0af936b6097812d024a3d0a696c0471a5936a689f95a106c9369638083310e7936766ce8ea1017a395a064cda51b5203240618e3e9b53397c05e8ea89b4b031406680bf1c8936067878d811d25368e09981271de92c1e2f98b069b43368481990369b43166c2cb90349afb35f47474d9d818a02fc7204d9b832e528a0cec19d033e01da2fec5fd096934d60948d349b331a54b464d97879242b208ec13d060604726c7c2451551363601f8e9a9b1709146854d898182031c71f4d8583123e026c0c1891df535fe0c48e549afb062477b4d7b83123db26b0c0d71ac135e6aad811a9aef19c4bd44c978dfe325a6b9d1d325b535c66b88e2d0b3238ec0b88dfa9ae336546b88e2d0b2635dc6b98e350b2a38ec0be8dfa9aef35dc3a586570c8a1d1caab8e3a9aef1d2c32b86450e8e15cc0bd843e9ae70524aa64d719ae6164c8f287470b261d243c48d711ae61b8c36c98570cae19343228d770d76143c30d896f22aa4ad43a587470b2648642b98e3a9aef1d2432686450e8e1e246bac7370d7535c66b88d738dc61b6409d81490a2535c632b864d08e6164caa04d6f8c86194c21f4d6d86160462184d15b0e020c22167c701059e1bb2424c503109135ae09f8a1693ef0ab44fb44eb8e1a13aa6b4c4bb1365359e0159490861313cc1844d65871626ea6b1c6970b0a600268dc54f1a3518ce31993849ac30f8c25a4d59846219a4c23833e9aaf1c042e9872728a10bbe37482ee9a9f155cb4f91671111352e380970e9a934da48cf4013808e004a6a3c1a9039d28ee0988135026e3bfa13dc6530c9611c2049c031012500161f5800480cb55f4156823706c61c8c34c8311063209cc13d8065027a035451d92d09a83491c8ea437d853a1bd41be46e18d2a58aa2f7c5d10bde5a7401381ab0dc134fe34d95889a7b12e438a93749a7306bc0fe4d379fae106472f4d35825e04cc7794d3388f62aaa698d0011cf209148134d2f8e1e1c2c3868bba9a5b035403b4d2b9a5639340668e489a5703240628f089a53) (ReplayFast.packedGroup 6 0xa845d98c3715be366c5f549a385120a2c03b4841a3be307a0e3c08d038e1c6c37e85270a36268cb348a2f0ad60d6487f94a91082238e2b5867711c528be14c827d186a065c56e94a1289d268e04681c70a361394780899f84fa0d6414787e718322d242a781970c72305c9658a2f1a4d071e046827d133e146c2ae81c70fa3146c3e8499f9a0a30cc3f3c197003246c20e3d3f5038e3b9a074c4bf1d350236074877d011a1f9c0748357100f201c6638ced0de6155c39b8755114e227c8b191af255a3224aa3951b276e0d7c5928ce70af21a0481f8ac8811b03a43be80e90ef61f9c6108ced2d120234663486782fa425a403c71b097e16043998dec8fcf03a43bd87e7011b03a42c0877d02e202323f3c0e90efa1f1e28d87c708fb146c77a42578cce157c23d88a081d303a43c1825685cb394c7ce425785ca055c172899f1dba11f425f874b01d2219c12b86f30fce46a4458878d2e3a4fbc54e47e797fa30e4af186671762492c4038c8724aa2c1212bc71b18ba308c645868304ae2c9c3f38ce90b9a465445a974515951f9e62e887b24aa13d4aa783690bce421c1c88ce284af0fbc34182330152095c67485cd232a502c458866321f2338c4d1833884af49ac43d81d90746095c3f3844e933f0b940ab899f01d23c4423e82e51d1a13d443d8c3d0de643dc5fe8c1f0d061c2cb798a94987b308c6749195116243e4971935f170a0a845ea49a3853228aa4cfc2e502ae219e23e8cf1184a167eb898acc88fb0b94074859f1aea055c28d8dad032e3b7425f8953102a21841ba83730b42169406782130a9a156c23c8bf71346267c61e8867235211f42a588b102d2058c27c90f9220a222c69a941e9aeb167c17280e90a3619c47888dad02ae065c4a98d749b5b065c7a14d7587fa146c43085a10b4a153423c96f692a7435c00c91a91805167e172815705ca12fc3a580e90e36146c0cb8e3f1dba39342cf48678c8e193c6ba459f8a3631b464f855b08f6167c433882b12a633f401d8a2b1cd236b271fc0e905ca19c41fe851b0ad205b422084790f8e065c61b8adf11165fac2d242e59c7e0d5c0748e3f05ca3cec7848f4999923c7444f90d72352465463c91df19893c7678e93a49e1314a4293851b032e3d247a1851b1902477c7888cd724323c227a4c197235222d445888b722c61e343c893f50b4216944fc854d243211e477f867128661aec12a868f163d3cee0748e3f05ca3c4c79d8f491e97433cbf888b126453d2664591df1e2233a44428c5c9e7703a471f88d905c93c4e28d8efc85cb0d5c28d82e519ba1f1c6654e4d8aba5f12172c51b09760b9467886f30aae3c1c6468f111c993c1e2ab86f309764aac30a88570cc220f467284dd071a179a172c51b05ca065c96591d9193e3c448868c6c9c7f3cec07487831909349e363870b1c7e307a642c5291a4e321460a8cc90de63cfc7898c792432477c783867d19893cfe60a8cc90de61a0c8d48f0711621e3478ed3ef2865321629485270a363c74789921919093c761f997f1184659dc4514d278a52149c28d8f1d1a4e065c79f8f438aba16843c893c49e7f146c60d8c8100323c4443097889a4f065c8d488b1116e1e343c893f50b4216944fc854d08f2486422386711dfe5d8c35d86890d1e58bc1b580b922aa349a79dc0e90f063c6c79bccf11e473094b448cca9e37146c1728f1b1e3b146cb664f1baf92337278cd19519d13c5e346964308d93c563a0870b25ea4652642c4bb1e2a1bcc9d288a5113e20f486b84dd071a179c8ca8c8523be5d72642cc390722321278acc5d1426322c34692df19c600ec33686211cd21aec24d80769e2719c47888c8b18f22ff43798557274a578c44f8bb121ae4654643887b0d12186c0f78a17094a1aea788c7371db13c1eaf18bc3107e1d54363870b113e3314889925506722c5a77fc6710c4225bc252809d1d293be68a286ba9db319c4b7f42e58aba0b92726cc5f0cce1d64452883d09ba0e341c885e719c9389e19880769bb312ec95496d09a470ecc31d4939863a24e261dd32710c103a628d80e91a460d5c77f8edd1bb230ec6768c5b191215849aa93ca9877065c61d855b0b4221843c890d7278a46a464d4c3b987631a4be691a89bb333bc6828c6b193a1bcc9884d2381d2146c39b87891c9a1cec3b18f0721fe348c4208da39842316c6448b831dbe2b22420cda3108230ec5ac8a9f2e5e46a26d1cb9117ea30042ad933c9a4733bc61a8c6b172a2b7464e855b2fda5742420c55b032e348a3e8cef91a0903a638d852709ca1ccc39b87891c9a1cec3b18e270e8e0d5c33b8f07097e2ffc74683fd2cd213e427a816d02c60544ba482992d86110c6d18d890fa20e344208dd905ce45bc6dc80e91db2441419d91e3117246548d4943508462c2276ccb49152e30046138ed9235103a66778c3515ba2e54a5b8cfb032e3cfc7c88f8911e23e6407483cd0f593c1e28d8f01088a3084aef8cc6888b3c047838c19157e2de40cb80192ba220548f1837306ea22e418e827f235246542bc8b1d088a31fa783cf010a9e3c1c9db94351e131c2c60b4f078a9e163481c905706de5b62780ccef2d9a336a77fceff0f8e331c6a78ac89dff34146768cd91dfb065c77dc54f0b421e442024ef98de64d146774ee79842065c7734ef5ad9a3362779c5811d19)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1acc3a589992a4a03bc2a28d8d2cde2c147df8f451f8a3eec7518e591f3204ac1ec84e7017a13447dc4b058b2e408240bc8170b2e16648394ad384222b4a50ec59b1d09280e85b859b217522fe0e184748f8f1f1c45f8fe88f8f165c2cc90b28137026c3e348e38d5a1b3606e861c81371e2490c809b11c61b343388a031942332c55d870d0cd21bcc98e86830d0a31e458b83f91285280e2ab86cda432238c04d8cf1199232c425e8acb0d9a322c500c3f32581267e0da803a8d9b19c4658870d0d1a0fe42478d7712861b34593495387e62154b9048e38b161f4246ac51d1dd51b363b686850f1e22d40ec916324d647848b0916c8c5b065c65d409b8f8e18b404d86cd0a9e306a366c09b0c5a1e2436687d10b0e153c66e870d0eda22c487c88d516f6574456048d5a432591c6bb8ac1013a48445e596a30652188c76b48179f7e16547de47d19f86165c83d46cd8a9e32a2316c09b0aba1f1a04dc6cd0f8e18b404d8c228c5b488c31687d1181118b62ab8ca12ebe4864379862d17865a8c1948789100f188c77f46cd8d9a1f1e2c5907c8d9b1b34611855718291b363e38cb1170a3324678870d097a0a7436647c78aae1f1c5b947d1afc230523e3cca106fa332a26ec6a109b91d8e2ae855b18d11c0e635847b193918ce15e824514e1169ebd58e5c8a6f1a84b1744fd800210642088d2089df153c25d863289bb1ab432e44458f560c1c07a8dbc868f1a3423b41e983d209d215ac3e51c7503a626d881721e5026e2d38cf0811b149c38d808d0dce532c04d834730ae03a4485857f0ad60ad21e7ca03072226321a3c08d144203a604d808d0ba6146c272835706b203a43c187370e761dec0a594350e1619f475b899f0889071e2a7855b18a103a63b1809b838e026c293808d2996000432985d10c8603a45098a030cc20e444c69819091e26dc30a89e70efa15a415a40e9838e026c293808d299605c451087370e761df41a381a501d10d1e00080350ca61744321986f10061ae4c0c94eb243238f46ef820f1b2261d4099800b14024fc20e3c09b0a4e023432981c70efa3a442bf94cb02e20ad6510816d00b6044c67984ac838f026c04685272996194c32181c70efa0ad435c8e870226069215ac08d0296026c7898f08838f026c046877d02962c14074c08d0296321404dc08d0ba2174c04d80e919da339c67088070de61984925814a81d3026c0ab87c6818b373c1b78de28137023400085d10ba6031404d8ced19ce33841c884e318b63bcc0a5409b811a194c06285270a36026c2c08e908137052c2e994350ca63a442bf9195116e1e44959809b02262882062c7c70569023607487830e36031407486fd097e395c07481c7018a023429383470ef633ba1a3c3590ad643fca5488e31b4503a606283470efa055c074434999e22b345c38c5f07ce3392074c1c7018a0d6c15084dd0de603a4297894f2bc6286a074c71b038e0d1c1ad8701018a59a414c84dd097e1d2c6a5803b01d213d443d84ef079e5d1c1a444ef984a5d1c56644dd8e3603140e3834706b61c04b3482991846284c5658cf101d2513c27a91e310f622e478c4347818a055c0e38a0f018a1c6c1a3858101d10d1e0e38c21018a33b437987d12bc6396c2bc40c5818a0d5c1a3877d038e0d1c28d84dd09de3d22278d1a918f113be28d81c7068e13742778f1d113e46bc86b932321c113be04681c7018a0d1c28d84dd0e9a13c41a984ee89e31a348ef8ce90e1619f48c08c5d0ce223dc24783f909ea562c23844ef970a12ec8c785290b1a322c2778bd509e233a446a919489e31c6c43d84f10e6651a2277c2e70e1e0c749bb92e91bc214da26ecccb19e23c1c56684bb0aae1bcc6468889114a20f426e838d0bce33941c88c5f0ce2123c1fc8e871aed0d2655484e3158d0d1e06281c7198e0d1c4038cee868f3d2c67640c5868e1e0c1a3877d038e03141a384f510f63cdc1e795df19922aec1a48cc4879f308c60f8a9506931bcc9294203a3c6560a062c3470f0661a42938529011a071c1a3877d06b61c0479b80c50a9a48643388eff0d7213f427795df1e7e31e2062c3470a4e14a4046835b0e02200c1a484470d1a1cdc35c86af09fa05c4ab8977b1d261c0c6969229302639ec8428fcf211a40441018039018a06541e78043240113f674e863b12a649ea1a4c5270a5202340e3834706b61c0438d877d06922874935887b00ee13f4278828b06d650ec0fc82a91c161bb25d9c047009a11ba505c1f50059254e6918e6b1a590d261a484ef1a12332425d8ce92b5a322a277cc151d7a308a1a4cc25199633c46758c8d159a08c4334966711110d1e0e38cc718420ad43bd95df19dd0ad66638c212d1233b20e3c1c702ae13bc3be808d038e13bc3a687330d721a8c35781710226282c15a871b12a60d4c3a685272ae2179c9588349068e053c32e8e5d3026392a505c8030b1a0d161a181971fa10ad627b82b3056a0d1450549538e9a48148e28345133513be0e38357038e023438d8789051e4e5c39984ee88fb065c49c41c7838e1df40e3877b038e1c6c23e8581121603a223ec08d04fa2ecc23e41c7838e1e0c4a94a2f87e2438a4a9c08d145e200c13e835b160a0a841b4819706ea3f4440b88150afe1e3486b90fd12a52c1628d827d1b5a1f9c77e8c1a945f023478d827d06b6) (ReplayFast.packedGroup 6 0x350a6afc00109ae357a7a4c06100b612d2706d44d1c1a07e27a2c7291a42140c8634f43846a0a32751d20f1d453cfe33691489e7b6074706823e9e770bb47ca4ea38b1646742c743139d460c4a79bc74d1d261abc32e4ed59f560bb47c94d7b9daa35ec7e941cfa2de4b540e7802b07313c9633896c29e435bac7324d9787ae0f546cb4f1d877e23e278dc5d30e96100c9ed468b8d161a342c64f198e520c5278acd4722e2075a1aac3552056404480290991ed23b4484980c1040d3c3681d8f6105da402a721cf0d0266390a786cfb1025e3c32308cfa30c222aa2685d0811ffe41b4a478d0a9e27402c80d82511d893be677c907a9c631d34b7443f5805a26841fa48379e7a20dc85d4d5d800228ee6ae84d71c6113ee27d92488afb15f451d8faf025e04cc7854f098a52149c03b4c978c32325a74bc041007e3a5a783c21d22b91c0e3818cee9e034d6c5c14effa0f6139c7b24b2b80da2caa680c1bf0cca0932417cd01105e226a77ed1c321b24f62257c711095d227618e889c9a3f4c9c68f4ef9a0ee166c7e14ef784060ce277ac6ff2cc506de01d8cd2802306dc0084ef3808e01341a34a3394662a7a777c27f1569282e2e6868113790ed639396ad2a520ed45054eed8d0240fa3f2c27f045e09222f7c6ff0bdd113e1d3883310ee113cb9a87e49d6f0e9c4538eb711493ba625891a89dcf08c41198a669dcb173478a4855846a215268bc2a505c10ec634983b10c3e5a4a1c0c3811a2d3b5e09e94309d7b076421943978e8a0a7437d8396992b603464a41f783ee10ca75bc877108e5a943f24eb5871a325a756c31d21893a8eb0b83189d4307643f24e9b8e321bfca2c4e93846e0a32746c6fb2dcd3a1e18e829b2c693a1638a829f112139eea5d876e9cf3466c4454e6b86860d9a730ce611f8539a69ec90fb2cd939961fe9506910f57ec18e8886815700fc0554d8f9b1e406a731cdf723ed39868218e5f86de4092007c20b001d35be000838d1add38b62ae8ea081fb03f47164e419c820b5c0eb4dc98de65c7a6b3c223039d022e0458dc884535834a7882290e7917be6b385ee9cbb08947204e5b9db218eca0a96dc9b1f49447fc8d8f1ce9395e1f193309b9f0f8cb1146b1809204f44ca811e8d4b4a2c35886a52b1537066e08dcf2b5d370634684732b5e186c6e04e5381c2208a726c55d0ab6269212ed47d0e3a0972236c46d2b7211ba725c2af28f9391e3388ef883d71b7437581ea9c7f1c746904131825604c477b4e3ba08e3f341b790289c4f09641b54431875a1e22214c4311ae210a26fbc6490ca21aea6f6c72f0e6a04f4a9d40f1acde03c4a454de38d721e226f0c46b01aa1abc2324d7f9cca35fc7234ddf9da63dac0c48fd09b9f0f842374da39b4641aa6ded07d20f6134c7944da39e4a13442698f20886f10dc8414da1a376062a6c6cd8d1dd11b6636c86e50625366e24a849b22993636772859b1d59280625e8a009aeb3ad47a981891f1d099e13396e522c11b4636886d90e79356633b96c29a9316542cb8e5e9a6b36849f48f9f0b2a3e82501c7310e561bb204bc1f7012d1f4650187d10b2a165c7e54a1d943a398a693c3cd21493486380945099e73a0c73085991d1132ee2ae978c993b14745df4c3981ba01fa5e1cd2f0ed90e2e1f183dd071507260e482dc941b19a477640838cba020cc0e4a038fa2422c2cc8fcc90ab07cc13a481794d22a346a48ad88fa3424c846859b1f9d07a611a81e888bb192413a409b813602f60008df109a237ca04dc09b017a11743c18cef0f060eb433b8caf198e316c38684bd07e221543b6445d82ae026c05e8783184233bc564888b23c622e43b6870d195d02f605e845c8f8f1f1c50140bd82ae02f23aec817178511762c582fd8fa241f205ec09b017a0eb433b86490c82529c0cb8fc318723edc7e0858f06d6205c22e84571f6a28343ae847505fa53c413a4a0db106283261cc36914d7065c7db4269854a0cac9d0871d2e7902f63c1809b8f12026c0ab8269017a30e454a8c09184a308c53591bc987309a405e809b0e9630e464e8acd0cd208c4c249063170e0da438082a506564e8419496a30e3a54ec18a86212291327687b8c38990b19f461ec669306930e661e907c8b3f08d4bea4269817a321405e826921ee167a134c269017a026c6788acb046230e46fb907b0d1e271411a913b18ba19aca058c8b0806596c33684d11a2e41b2134c0bd04d2321654a8c09184a308c20ad1bd11621e349f74349a1f21e346ac4269817a026c61e90f7190a163c3a5854502aa10541b4871d04d226e44ff82350dda28ac9028701069109a673c868d08061d2c247867108765b0c134984e882b163c7db8c872a4a059c7b096471cea062462f84151d8a117482f4c87a0c2134c78f4c85959a0dac5948fb704fe406cb1f95a7279260b47624c3d959630e46788acb0b1e30f444591e31172465467481f324d530f64dc888b23c622e48ca8ce9076a21ea61cc2311962308c6788b270e1a3bbc19e40bd8136055c05e4b178666389a05ec0bd20fa02f458b8bc3a0f23f042cd9074962f02f47e086b92046163c1b784950936418c820899506d1280e5018fea817b02f43e84b05894a127c03b48e380e65e42366c6a111c502f604d874b0b1e111c34688170d5a123c24a849b08ae117436688170d72)) (q (ReplayFast.packedGroup 6 0x23da2e8c001123116ee00095328b730004a8f456780021ee216bc00105ad0c060008300859700041654507800255d2282c0010a0913f6000942e89ef0004487444b800251b2187c001061d10d600090da81e7000407944318002455a217c0010a0d108600084f687d7000432e43e180021bb21e7cee925590f36c0192ac878b19f467f43bb8f025fca149c88905260952190c2e70222468c7a74265a2ca000413242e3a69e3fa216fc64f08122704302426188065a62114c0331ff1086e00088be840b0f848f941fbb01a30aa0e9c6851ded06b62a78dd881f31b7407c41a58d2a21520ccc5671ab1061636a8e0082fb10846e741778e9635920a5c70113e100ce0198ad2824710d421740e38e2217e2062c697077502f60b0887c81331bdc404400f879a003a01ac7110895002e2b5858c8003002c00085c50179000601a800b119600d44c2804d0092002c000838d0b7e171c2da8e13013102f601a88cb00150266a5687b4806b026400582c500690266005803501c2026405e8ae70f9606b205ec0990016394c01a4099806a171c0054035813202f401a8643075a28840d240998016171404c40bd806a002c04c81490b764794005817b02ee1ba42e885d70e76451c0ea80c4813300d404c8a2100020e347098643075a02f46d7409981322b9c19080350dd202640058177228e05ec57381d3018b1ba48a38d6f00020e346e18d531b3e34640cc86331ba5026601a800b028e026451080c523ca00d404c8a21018a089c00587872391031639c8001071a384c32183ad0c961aec05e8431243238143bb8e38817b002c2da8df88133002c0a385bf23ca002c0bd80350e72048c36d4035806a023400580798292171488d81a0806b002c0ba800b02fa357432a800080171ba401a80c5017a052c01a80c5017a026439b800b2ea653fc02580490dd21744c3782e124c6247c49480791bf9002e32181850132002c0fd80c500020e3410283e901c61ae40b385fc840b00d40c28643075a28840fd81a580020e347098dae830b05ac005c035001600046a984d91be5002e062818501320b7c2b880bd018a026439b8035030a360c35c81fb034a0814005986f24c61ba417080010ba258346cf8dfd04360f4c2ed895717122dfc7538b46830b031401a8001071a06141148001071a194c32192d8845302f4062986f006a498c37482e103f602641148783051e379c1308d251e0237ba114c1fb144215ca0fdc099017a031401a85b90b8207ecc3786e905ba1e820fdc001071a061670989d0829761bc16e40c5813200d439d9876806b05a4062817101320234000838d0ca6190c01a8e19291a1ae42e09419052d00d60b885d30baa026404697c1018a0b8cc378001006a1cec39b814b22365064c368185144248646c88dab1c8638f40058ad2830b1e0c14b414b818a026416f873b02e20234c3786530dce1e143bf85af0296152c0b68e3909fa06143da89a52fc2262a0c2ce490dd20b842e985d52f820694a9192d3281e0f141b48812818b05a40fd80990e7605c4a59864300020e34062808d0ba2175ca0c816d270e36c426c8184818b02642d78d9301321cec2d780c4811b14940464205825a04cc6a841fb8e6e026205ec73b013300041c685d10c86175c2ea8099017a2b9c0fd820507d606b411483ad1c2653041e789b91b5d0fae3748071044a0b74b29422982d607ea102c16903f702f41028229017a2b9c04c8001071a190c0b881fb298108a636980bd15ce026400086e90ba2175c2ea8229228e074c931892516fe26e41c88b7316a64cec53a8d4f170908a605e809902e22b9c000838d0c8608a40fdc1ad03f60fac0368e54845300041c685d11c2608a41e78d5d1442069490c84fd18962fc43bd95df02950b8e6898b4305c50816c3b80bd06422b9a05ec20502d202f4102898903060604a7187390a121b6a4c4c205013200041c685d10c8605a44c48e1329820eb41e78a211b5d26260b582048db7370c00085d11a32367c6c58dfc840b00041028d5d0cab134426c8d5a845300042e883cf1442190c0b683ad243228ea102c1711a75048e000838d0c86175c6aa40998dd2081404c8ae7035a01c411286552ca605a416e4099840a1b6c36980990f0e08a204cc2050132050cb29832b2546048ca71816900020e342e881670b621ce47648db08133262410285b10efe1e1404c818713a60d6c1958d5e813326240b6809893a735346d349898b7a08123dac0010ba226241c889d28cab08142d88d2a84f7037404f420584f62b9c102832130ed09ee1028d43028603bc091816b0b92041c3bf832b26e609ec1b48de684f719543748157034a0d44026827b0f69255e6cf89571b65357e1b48e089aab088c9c34d43840a34ee00094c71be108160b487870f0a1ba41028ae7297261e417081a506b534ae6af8e329a27011401f8d3a840b34ac3bf814b0f0a174c2eb831b0e7205b46898d55292e350c1278e0304fa61bc10291fb1101380e3258655269a09ca6a1c0011cd6350a6d3c353034a017c02e83349aab0cac1ad8d4d8db61ba40d2834324e90816000838d29d648741028d4c9a5753e4a774d138002002ca678d2a840b010c00080350f321e7c3d187d303c208140048da72a96344a6a6cd4d0001350e70184d71aa92d3e11282dc9027204c5a743c5878a) (q (ReplayFast.packedGroup 6 0x312438d87370e76615cadb8de1096e1bac4f68f191dca379c4a6901505d24142462c02100c215a41cc92c300c201742c9852b009a011c0b58d4a820f231c3dd81071436279c96189cf252a22c43c6971d131a16fe2b48112820f231c3dd8dd313fa011c026805d003a008402488cd118a17142df85111dd625ac4e684c909a604442738f39129a388c48f8106918b011c0268049003a006c46288d102ba35147708ed323520d2c458878d2e3a262c2b685c92b560134025801d0042273426483a711ee1cb430489ec9ba7374c8904ded809a0124ad54dd38aca040c297c15721ee14ba081c04d008e25ac01080610b923bac26884d302063ce41ce839902e619d4b6147bb808e0134237801d0036007c01087bb136e1e1cc2a47bb808e013423789c71396270c2c9805d008e01240308dd30a5626c43dd851d269d374e026887b258626fcbef89b4918f231c3c18dd29bcf012c02385f31d76112480b4de1809a011c8588ef1089242e26e9c77b14a1366638c8d98918f1e14023804d08de231c3c1804d0092374c28d8511141e376628e89dc9ba71d9c026804b008e3bac39b986d2b6e4b0c5078b8d25fa27d26e7c58d2326162a6e6c6831879370e20181650a9536ce95e875a9b6312fc3a5871b145536be2e98f108f431e840c34be18e6e4eda4c8d3b72326087c624811509262642588ceef16210d069668341064d26ee38089bb07c1072601189bb162e07225d9c047009a2ecc5f08f489b570ee49904bef97de0b726d4c6fb2cb10cd60a383349b4f156c9a9444d8d0602a422647ada6aa4b12151c2a30f59367e2a9912d224e216c865430d9fba3b6c0c48f7286130c3418495249b273f2c6e68f6688c7118c8f492109b2303640d044ff8df612ec9b644fd89fa13fc9ae4d8b8d320d843bc41f786c607da254c27f045e12a26c1c0f5266d35e602d8061096a044a6b7c3d5026e1e7a6b2c08d223503b60a2952526e603b48ad915109e622fa6afc13d2a7d357604694189ab7115c9894d599d8641542249050919b233474f4d5586863b1a6a9c3e715853546b6f834d1bb9352e0818f3909ae3baa6a1c08d2f7934ee0c48f9689fb13f48b54c6195ce1722254c669265e12a41244c4980924a2210dc6d704364bba623c4fd0241113622688332fcd07360e6803a8f7f08cc89487bf2599311638d865497df060c1704b478c2e48c4a4a956e80030cac0004891853a39ea1dad6ad009a0ed2194c3290f06055c62887851ad2316a194c89106521e0c5a34ba78a3a305a5a3d5df18a10ca626684b917de0d643a3856b062e237c3378c61153e172c37b9671174e0ca454f84cd0972318437b85cb2ce22d1c5d34bef97de1e0c5ac4bef8c261332448c78317e918ae2a68c16899b31143c38bee85831c3c39f86f505360c74aeb87530eaa18a4315876911661fc444884cd0581310e2b785c89633048407b8b189883006426d889f116243f25f7cc431a762fbc6a18c4697df31246a58c4102ae2fbc6a6c019113e4fd26a5cd631891350e3c18c449a3f12ec68f4d3b8efa311243cd1952869215642a851486e322ac40e88a70fb6092443c83709a3708c414e8d1a85eb08cc38881df05e92c263868c1694675c0c519847b155609fc5844d2b8e1a45e425e91749a4b22cc4404d21891a19242b6964928960274a4d88f888e71a342394d19a5e6386a689c6670cc23182513ca2708652dce2198a2727412d1e38e8701102609a25a1d33114552c669b99473228d07ee0fd8bf89603425484384d71e692b9e3c3856e95c358fc9744a6395fa2c6453183e715c11b0e36189bc95a705c4b0247d586a624722b7c5650ade1f5466c87d50aca15b42a6912118a2199cb8e86f3113e435c8de91a90ea2329c63f8cd5276e183430c980d199d2b46306980c9477603466947d58ade15b42a691210faa2b9c5688ad28fab15b42b787d518d215bc89087d510fe216c45b8881275a15e49d38b348fab44842b7856d0a9a2b443ea93a714752646349933328de0ee4c1f84c313212b9e25d970718652b4e25d970717e92b461f897f094772c0434297b08fab28ec5d487d5110128ee992870f0af1288638d89a10ba128460df80988bdf1d1c33985ee940748ac13c49f19dfe41c2137d2bf04de1ed24e9c0d725a100060008f448d3f000434f49d180023c524e0c0011d45264e0008f369313000471844fb800213ea4c2c0011dad036e00080da885300042144973800239024abc0012a71250e0008e268d4b0004352492980023782492c0011bd90b3e00082ce923f000471f491980025eda2cfc0010b3d243e00097d491ef000450144dd8002137245fc0011a4121f6000948a81e3000407840838002020a366c0010d991116000844484b3000412c4855800239ba409c0012a75119600084649013000471a430980020c223f0c0011a951f2e0008d788f7300046d447b580022b4230ec0010c39156600085588ddb00044c9429580020a52285c0010a1517fe00085fe885b000421646e980021f82213c001084d1b9e00089428a1b000428646db80025f420e1c00103851b4e00089728543000415046958002562a32ec0011421195600096688ca70004bd6464b80024a82321c0012da918ce00096f48bfb0004acd45f980025bb22edc0012cb5175e000913a8bab000490245d38002) (ReplayFast.packedGroup 6 0x6c4e68157003d008600e800b0042055c0238497091a29242ab805e808f00840ab801b008e0124bf089b48093012400583f307de262c25089f48093006c94a88b1230e002c23c948328ae11344f68d991209011e4fc8a01138d008600d870d30d20084023897d138e5c8445890f903b5011e0d6801b0ece002c026804921ee14bc4b29295116a21dc023836b06d23ed460f811310ea43041d3860d1eee171c0c4985c808f013402490891ed6139c84a4021835a61a4272801b0ece013402580471a22569495b85db1e361bac36e836b21aa012c809817921ee008202fc56113150176971888b1185007e4b390f713c1007600e800b00ba016c2d9801d00361d9c02680470092017c29d81572dbe0da41b58fb50206057400d800b08f24dac0cb86830cfa168c4df88610afe435c00f415d803625b45039195116243e444588da820706b400e405f803a017402d805f00c23774081815d035b16c4005415d80be016c024805d008e01846a8874d00361d9c005858d08b6114c1f584dd1cda35e2081c01b0ece002c02585a91b9e040c4f38a070e164d942998a1307e215c44c6410380361d9c00585a90b1a012c6e7847926d6065c075867d0b4647144f69307132d0076023804902ba3a2c0b881030092011c745801b001611e402681c50a2206b4386801d0eda16f445b97dd13cd071602480471d16002c2db801b0ece07142b887831e9107162db8de30e7639820d6c049008e3a2c00d800b08f227348be8861035a46b44e741ad8b7a002a0aec00b00ba016c40041038016016c03085650ad215042568ef31e91007638696fc8037448400d88f3035a016c005806100360074081878314b2057425689cb143611e43348db30a3607142b488f503b906b600d81030f060e4c52c415d943611e48e289ad0abe47448e289ad0abe1e3444488f28207006c528401d80b601340308a45035a21ec22384b28037040c3bf877d0016016c026801d0036011c03084b3124e0572081c77f0efa017c081805b00160184259829117661ddc0268047124e017402481a10ef63afc02e805b03425c0c94e81e72d05040e1b0810283bb286c02689e530da0e9c28e90a882f305e448b41c594b2272c30a89fc82f328f40ef895c8227013402391be820705e40e285f8814b08bc5054021983e24ec0ef88fa803f46543b6870d13a9002e052810300161d3c00f87890226077401081138a76044a010d1c50b19007e08180a5009a011c3bb837d124e1df402e805b0342013400e801b003e00840238a0f0f5261521bec0a50eee002c081805d00b61df40d08a0f13ea079e2a9801d0036011c02496df01d605720eec5730225002e0ee837d0ef60294081800b14a2283c1d289f503ce24444ce41e7808e01340f385711ce238a43d78931122625dc1e3c29d03a50e962b5811286fb29240eec103014a1e0c3be8a59009a21ec51e870b142607744f0837d238a271cc0285bf13f10df6026887b147a465445a882b0cfa1c2c0108061134a0e648c085e713f228a42bf97a1138d07768ca88b3108e19f402680470a3a12bc4e391c52f0239341f68403260a27e2005c00b0225040e08191210f0a1e1c52497df13ea055c87b897683b7222c47741038f0e040c052877f0f0a06b40ed89bf147a15dc2bd89ed2fc227520edc04d00961c643058693138506b6026804b13962914087c69326f9040e0818787146d040e05285af009a012c3c287871b321c6430586090cf6186439c9121020629244ac8a250e1e1bc4b7988e8820701340258049062a1bac15282ad2352145445890f9020625f448b88991269040e4ee897706fa24c2052c1030efe040c38f88c7008e0134237804b009206b44e389bf136e232c052896502ae26d42a98e8b15a605c44a391b31202077c75d8d3b1ead02960248047009a11bc4db871f137e012c00e801b066e057448589b1014a251c08883211c9e3dec2cd873705c50296023804d08de1c7c4df88bb009601248618901032e3f947a78f971fc23abc0ee81db07920e9406180a5021d06b608181ad078e017402d81a111910f1e38f804d008e01244f38a071216273c1d388cd1dc20444054894f2186241a0d6c103118e013402383c709d23bac3be8a490e6e1bcc30a8951035a197c75a8a2489d3231c08184e9009a012428d85110efa2772274c3c709d2154c3be8a4889d312f4272871f2f4e215c423877d146e0e9c3888dd909d10f1e3be8a0e8207231c3dd8103118a23541e397e11436139402e804d008e018446843c791aa231c08188c50f76253450d89e51892146c3798951035a28c41c683c6929b231c08188c5129a01344ee887b264a1c2c4ea494d8206231c3dd88c5009a012c0248c49129a15348c487370e361cecadb9857096e1bac87483150e1e1c2c4aa494d808e013446387bb02062354296850112d523564638103118a1eec026804911aa56ac026804713ca4634266856d0aae25aa46ac8c702061eec5009120918b1eec52c88c51bda28044f048c594b2284c174cd072da1041e43d8a3c8207231c08389f914b21eec0818a13118a044a081c04d0096011c0248565119a4b0c4f09295022222cc4ae88470206146c39b84af2cba28f2083c8c70f760174026804700c21bcc08385930aba25ac46289fd05d22734468c52b11a90ba6026804b0092)))) (q (q (ReplayFast.packedGroup 6 0x1172237d56d08de27c4588898118e52346c3390408b8b1714a0b48bd828e22f2176cf7f20320bb482b48cd8ade1e22465c16b013523260b581530a66026a105c20b0135231e29f85728417055c2b941438286594a0f0c479008f011c7e841a38416068c0f048c5992a30fa31bc7410e1e18da45dc5450ba10c161828b18912b09aca88405f80be3632437c51d0e1a445c69588450c6a5e6242ac03b139206a48e547a9853a36a2302c60b2bb6181221ac48f2db509663578258816f02dc34684348e271d2c38947258e8a3a122d7c70f2e2111ae3a587a8839300ac0e4405d8a9a017206ac46b01a90f2e1e585ae8b7f1b742df421fa76e464c10f83b917c21444185869308ee09ac0fc8725242601aca8745a78e223ada0bbc70102ed13be7908f2488cb1d0c27744218842169a06ac0d508c9202640481d68ddb1ccc37645ff810a17fa3f7cf2909b241b23eec15300591ed670b81868b7333f40de8cdc823319c421d40f78232047c26180f70da516a633686952dc9117e22f87b50b5216e2367c52f0e361b3c28c85590982072408747a7aa4a4dcc303915a8ee315842ad8aca81eb03d43b845e3949a54aa112c2250bc656543d347d99afa3c0a3e9d7ef20b51ebe2e888bf06d1006e2af801b0d7a4c42389c4bf28e2142c28a43ffa352457c12a438f898e00b2126c231281906f61268787049a1e0c29685d90b8609341c787af091e1a3422383ff097606f49c9885b115222ec14e8712837b19c425d85d91a1e103461b8c25169a25fc4c186610eb2065c453889f23b2604491587db235e148428f85350c7a06f49468a9a837b09f406786bb240218340de95f48f5f123c34683f90ce21d3431985d52c9608f411d858b021e1ebcbc088f9125201ac35d87370e361cc442a47af891e19c4a4d91c102de5b721c7c24d071e0ffe2ab854f0f0633c21c7c24d0b861e0c9c988590fb6215c3f8885b1152176468788bb267e327c1f98d41186e2b7c1c795e727fa2ce41fb8bea871f62445cb424d849a170c89087890ae219dc3d78c34849b170c1ff85d91a1e10345ca8add296e34145278a4b053a199411882bf049a09243ec87dd10de1fc43c8878521de0b0c67784d709b21682126c231053a093413695c10fdd093614282830cca0c94ae8824d101a0e3cabf43ff8aae176468786612d150fde36d892f046e1a3c1ae83ff029e5c8c016424d846206fc332879b0f4a0fdcaf4824c87ef02541fb88948b87170c3e9889798da1e0c63547d39a9e2a8a2e1c5c325ee2b7c2ec8c0d0f0652da2e1cc2f112d07860f087d30b85230e5f0946e9177603c5cb489796ba2e5497b8783172d1fce3f98278912b12ec118829d11e20cfc406880f2456216c87784d90a6921d6afc81f1256209d2403c38d21dd017e02f8ee30b323aaa400c70f1d591f2e1fc86e68f77328c63d93b71999080e10195d08e9f059485b471f88063a44b968fc2880310043be877b186510063bf871f0efa1dfc20684011722065c2af8667114110063a784010b0a303a200d0c30e2e157c3a786670e92065c5d093cb1142227c4558479235e207460790f308022d2443f8c190f5312fc0aa800a8e9f5c743a7855f11521e44be9474f8efe1c7e3be8c20889f19fcb35822d089d066e51c819b15de1c7c57d91a911621e343a78af883371c7c57d819b15e228e457c91bd11621e343a7c6f3265e29720cdc71f15f6066c2bf8af31e9628e457c419b8e3e2bec3a78117183e19f4385819a8e9f1c7c1b58afb15e63d2c57c878515e63d2c57c8af51222153cbd98aec833743fc2a6856b03362be238fc77d15ed1c1e2698f028e0b0ca462f46c196261f1a04bc4230e72025a32ed13d080919464719442860b0a94380952510260c148a346078e5222fa2f4c47b0d06006a2e0c32918d516fe2a293968b7b1fc4b6345b78d821af4a2d45b3877215ec5f089910a2116be1ea83d9214d16a6328864901ae10d22cec13f0f95165e07996c08017002c4dd41c980160722299c00b144114be0058f0887eb002c1fa45018016366a274c00b162d026e005809a89cf002c58244458016111225ac00b1345129e005880682ef002c0bb419d80160672249c00b0925048e00581228757002c1d542ef80160bba250c00b112d1276005896e88b7002c5ec4453801617a2226c00b0cb910a60058a088793002c38343a5801627fa1c9c00b13f50df60058704861f002c4fb414b8016052a148c00b13d5079e00589d883bb002c24e41db801627120e2c00b094d06b6005952082f3002c4dc415d8016256a089c00b135d043e00589a0820f002c4cd41038016265203bc00b112900b6005802c80c3002c03b405f8b2e1654754405d9a9233ca02dc00b06a6256a026c429061e1f1a025c6710bae582c1f540499daa3d1a023d0950b36423a010c5670991007e3b38878803b30ec2ce401ba21e1da2005c0210016006cc32400b8042007c00e854d0016016c03087af0f0619dc25a4021803a007c01081570a01008600d801f003a181c4be401b808e006c00f800b00b60134025806100ba478c45c8021096646540878a3680431e0c0104047803e00742a6800b004239c418b86ad1e91008600d90f7009a23bc44591e3149222e48ca8106803f1e140d6801d0016008400f804713c1007e2ab800b003e011e2e08c48803f) (ReplayFast.packedGroup 6 0x1c40f585c110250ede15f83170ef602ac2b581cf032e1e14255842f0e721cdc6e381690eb9073e3c280ab095615acab488ef039e152c0eb86272bf23ed40ed858f076e05e22a5c56b02c6529a0e7c8ef0f0a55a421781cf03ad10be37e856b01561e143a395f903b6163c25f8c4506021b5c6a186ed1ba10c5e3bd8785015618b415f8f0102ae2e44ae891e311721bf42b587470e060c5c25f8c450e36152c43c842f1b760554323836906d60e941db8fb48c8f57448f188b9101a48ac3c284ab0c8e3fe40df91a91921191e3c2808d02c61f4462d93d7267233822a5c78501560afc78086fd02ae2e443168703062e311425f856b0e8e076caf68023004e11342a5949d06d206c43279609051e28cc8164317aba2478c45c83291dbe4f3463942bf8cde055c2b5835911be0c5c323854b097e1dec15f869b86d24192337c78501561dec2c784bf0f061d1c2e0871b05521ebc2b5835911be39c43b2866f2ad223bc0b0815f2392074416d83a10e72363a337c2a705323edc0cb905f17221c0cba78e7a8c5b2b246998a9e8c3314f422d45c18dfa3112243c36d0dce0da2055c56b01550f4e2bf96a6867b21f48a342c389721bdc39240ab8ef60b0c0ab80ab067a0d463c18b48867b0b0c0ab90ff0f0a0c5c3378c2102ae39c447983170cde0d6446f82bf16320da42ad8579238e303a161d0ff05861dec19e831711be0afc3378785159219bc55a85790c5a2b7219ec2c30ef602ac3c28a7514f643fc539870d0eda22dc3c881970a3a369c2d28a7108f22392161c77b0f0602ac87f815705862e5466088df06b20afc2bc836916325192161d0ff048615e416188df057d0b0e05590ff04622db4386876d116243e419e42bf86b22fca055c56b0ef61e0c37e90ff02ae0ae43c280ab0ce63474a1a82bf152e30d46108c0f0e16065c6d38efd0b82066cb318900857f1d1414e869b04620cfc40591e3117246546d48cc0815715ac3bd878321fe055c2238351057e1a6c15c87852ad2075c0c9829d0f061bf42238231067e203440591e3222648ac3ed87f11172205430c83730df206fca22879521de340418d831d06460c94161860d07a602ac2bc84d908ea550c75943518dfa0ae43c28a97186a30844ba8971181e309c0cb870d12721db42bc88b5116e22e438e922b0f22207452190ef06e60dd4306821507a60c6c19282850e7a016428d88390b4216942088486857f15ac3bd878321fe100c14e82bf0b8219dc3b08231067e20348f1922b0fb622e41a886188ec315ac3bd878321fe1a6e56e861315690afe2b5877b0f0643fc0ab82b90f0a1d1c206890b057e1a6c2ed87a10ec2015404d859d1d8e60bc1b4887503aa241c2ad8ac8920f0a74118833f101a478c91587db1172241c30c42bf853a0dac773833f101a478c91587db1172186448982bf21de340420c8fce92272b741e38a668f43176c3b087a092170a7415c822d1bca0cfc40691e324561f6c45c8619120e2b749e68ab48c33186467d4907857e43bc68081bf08323e323d0c56b0ef643fc15c87850f42026a3b2c7010f0a1d943c186770955006e23d8683003513ee2c084fa91c304fc4704905822213b40c883a3014238a2345c4b725711866aef868b0eda15ac87f870d1969182633986092a9e325a217c71b0dfa1d1c30c860922de10bc27a81ab1ace3a6a304c6190c1252548b748fbacc623ec2c78901923205e247dcc4502aa0e9247ac5cd0cfa26f2479c32917f123be3c297e888bb11747d548e1a6ba1c7440948cb9c8a39cc82748c991162d22367cccf23e23142354c195064a0dca34fc57501f614020f9d76b28c207cc4ef46078c0e1aa47ec84d31e091a2e3c18cce87530a842dd4393875200b208fc11f024201c4014802703f2181207dc6eb055e03ec1c946078d52134426c8f0a8b775aa43c385650aea158c87f8d832a26238495145b3a32a46a466a85b318fd14063948654880310040cd44fb8e4257b4235445d9d8206247ae40c38d1e1aec79f845c817f02fc7f280c31d5d13ce2798606894305946ff42c78e020b1c1f0443d887a553a205c169119503be07782ca86a343bca248d0085ff1024016427597b60bfc5ed835117be1e1c13a43518efa2f6a13ac275179d0bfe3c18bdc84eb43dc5cf8d6302ae2f12134c16d06a108ae34e86a707d5049603a806d045601842508b4e8063049401840b78e9a4a2c06b8633016d082e9c391328007000c0e2c333020a2472076c7010d6611d2001c003066203b43be878700ea01b40e4891d02be2322001c78301da0a9c380874d09ce0714105871b020e31140ae83e112f615cc26086b904d2451c89993ab05fe102c21795b10d1621ec00182750efa0db2205c51107ba565c030426989ce1d340a982690d3e127424d840a84d35ef4280826884171df40e284e70f0603b4a21820a84d3102c26e40ed854e03b439d914681db1cb43c183e9054e1c043a683e101e603b4134823702ae0b140a9816b11e616ec27d87870d9e035c25292191d1509a63a682a701da1c0407983e111de0fa41a6815302ae23cc2dd84fb09821df4367836d094a0f2413448f3ac161372477c14507d2454ca49823d0a663882110c227044123a60a2809a80630104018891a91c720ec41e90d72651236e157972691ab336c0de8cfa8c832d0c1d0445d8c82)) (q (ReplayFast.packedGroup 6 0x13600a878315b9007e11889a9121a1b2ca024015802a007c3c2877b0f062ac402680c119de577c610404d956239c43c1877b009a0a8c055878518322de465387e70406090c10096830d0615e4a1a91ab18fd01362a784bb15621e0c3bd840d009a065c1e797071df625d44b88405121a147c290885b0f2222d445c85350b461f6c40e863d0c5e601c1ba8283240101367388ab11482346c61a40158f06013400a801f01561e140608ca713e627bc0e38c19046203fc3bd8cdb0486065c3f3801917925a0c1418285102a21848d583730b42168c43c81371ade22c440290f9068103fe0558c51015631fc1268316818302ac3c28cc6809b1dec00a87830156314400a878301561e14663801f002a03043c1804d0156156c6538bc90e361c3c3b68197182e22d445988b70a3e48ac41e87910f82168c24180ff05762de42e883ad096e333c367818b0dee0e4499c82110062138207fc0ab17922c741b6880106fa2de2060c0150f0602ac62887830f0a02ac66387832da60a3c055968306ae156c12a40158ef603043c1801501fe1e141408cef0aaa1e0c1ab96d3051e583c12ad023032e0ca207fc0c10f060054140866b0f0a15541f884bb06a25b4c29a8859164a08bcb9c86850d85030614095c5050203043bd89110f0630d2060c2810f0a57143c18c2080cf1f8c12a40158502005406089110ef60d6438d878317d2118c61a83ad10fe215c41e8cfb181a24dc0da80ff00cd0d663c1801f1981030600a80c106a3244414040c181821dec52040c18f06005437d84bb0e8602ac3bd8be911aa0d4406040158f0a1dec1db8281002a1dec1ac87830f0a155427f8bd286b31e1459e8b870e1e4b7200ac78506b21e0c140801f0ef6100400a82a7195e1c6c0ae83ad02a60db443f853310b2216c91588b710f2593cc148ce0802b1e143c1801f195e1e143c184bb081e33846108bd30b961bdc00a440f8f0a1e0c610824d145e32246d58ce688031e141dbc78319dd0eb6339814a85030a043bd87831ad231aa1a8c31d249e4f5440c432986ae5b4c14781651f350a063c2878318b5007e140851d003e5b34151404d8156013218bc77b19b50afe38a9068854702ac3bd804d8f06336a00fc2810156013418b8351003e0a8c2b88831057d0a8e28e870d09ca06b4194401f89ca007c151838d097a1c342a786fb264e20ecbf140c18f0603045c6401f89ca1e143c183ad01820ca400f84b1259d0eb63c18ab116910d46aef83170156184c3c18b78862f0134140870d0a3a18ac46f42bda1a21db2026c281009a139455883290f061c34055876d116622c441e9187259e4324667404d809a0a0438682bd0eda1394459883d06a239c43c183292192309a15ec04d0502577c3c1870d0eda22cc41e84e50156333c5bc8e7121920ca2026c04d05010aeeb69847d0af10136386876709ca02ac3c287470a3a12e437d8613057a0ca433b8571062e153c2328d1f003a4c9c0c9847910765f8c26f838d0576371421c91c12c5e161c026873b20ad0c5e0558ab1057f1e0c60c42bd89721474386855b25ba02ac3c18abf1422333a140c2810ef60afc1d68783057a13940558785062e1c14663878510fe21645648a0319c10c5e3c28ab1062d0eb60558785199606f467242bf8ef60a043c28783057a0afc5588cef0f0a0c5e3098c20857f1e143c184e50e0a0304055878519de331c4428ce6857b1e145c142a3815617bc39592d485031dec3c284e51ce21c143c18cef0e1a1e1467780ab25ba331a052c66b014909be9da8274840f117c13741cf9f6e40ec1b7901a833310045f840c18e321822055c77b01820ff433b856b02ae0afc05587850f060eb40b1816d02d2183c0cc844308f2372c1c68d89039e065c207828105460af41038019040621b433d867d0d0643bca1a8b3f1921081e2b5878301820a040e78677075a065c05582bf02ae1e140b4816d033211e41fe860f02c6372c6c4840f054624e415e857908860e3437e8c0123520ffc45a88b7033648ac3c887c121de16940c58207184d0af654b829d2ee239ea151c1972eda1dbc45888b7117243e43c887c1103a16940c5837506e604ac10988c914de39ec9af851f0a3a0a8a140c783057e2e543c18add0f06055c61a81cf032e15ac06083fd0cee1e1405583ad02da110c1c6819908f21e0c307816902c61bf415f95d126a22274406880f166e15e491587910f8243bc2d2818b19f6081e28d810911f658dc6c041cf8f0a1e0c677878501561e0c0ab82bf2e9e2e0c6108203159103063c180c0835b156c60b40c181821dec0ab80ab0f0a2b2462d8cef1842093464440c18ef6055c15f80ab01822e545b48a77169209345ac40c1832e02ac15f8157062e1dec3c284ab076e065c05582bf02ae0c5c3bd86fd0f0a12ac3a381cf06d60a3c7e5956911de0a04766908f0b1e12fc62293172002030482282bd1e5e05d482f40c1a002409c06081470e76070c39c82f9035a422c7b39091201e34c41288206876f1e141b485791f960c7482281eb9656208a0e7c197015615ac18b87850956073c7e595692392058cabd949f0759073e05582bf0ad60c5c3bd871d032e1bf43c284ab0e8e073c0f58673294e581c1db84bf127a0234226895729220dfc28a43b78b1e3f920f5c2bf0e3a1bf43a383b703aa075ca3f882d1b76) (q (ReplayFast.packedGroup 6 0x47bc0378b2b05ce0be4b2a83c11e263a5c82f8d970169067e0c39411305d040e29d87350e5e040c39d874b0b2e3432081c5690262055c3a5872f0e6a1ce408187f72aca2b54320410380ee430c03b877f02ca1cec2b4954f2cfa1d2c03e89251c3635842a097cb25c101de00a807d119a1e2409881570e961cd403b806f0fee1a7c4928103033e15142bb92d10345067e03782912bf23462081c5b5052257e406ec36b20c901de00a807d0f1204c40ab87350e7203742da84a102c2067c03b9565020617b41b48d8e81bb00540a1807d119a061c00a807d0f12055c3a5873b035621f42a28c4301ba040c34d41ab802a1cec0ab816700fa23343a581310f121bac95b8da328221cd4375873b0e721cbc2b3821b2aca2b540d1c301305d04c61119317002a01f409888cd0e5e1d2c39a856702ae1cec39c887d0caa1514a128a2d034606ac2f18da28357005439d807d044604c43c488cd0e9621f42a2872f0e6a159ca1281570caa131449281a3065e06ac03781790a9244840e185c708da0a020e1c0150e7601f411181310f1223343a5887d0a8a1cbc39a8567284a055c0d1832f1886061c0ee8c38835701840ce95971885068e1b4813c82631cbc3a587350ace055c098853f0a7621f4a9783010386430cb84853b02aa059405c8e1a82631cbc3a587350ace50943a582230346151409841a38e6a1cec03e874b0e5e1ce4af681db145a06ac43e86550a92249411181a3030e368c70d95bb1011068e3bf8223117a394c8e488230d6e430c037846e82634c5c43e40fd802a160c8738788816b417c83390611cea3fe48058131034501f607e807d0e6a1cec3be87870d461abc10e93b90e960c5c05a82fb074a089c2038694844f4ee4c1740b58e961cd439d80b510f908769dc874b05ee0c0405ac50101690566831905f0b2a418209ecc8720c503f63c3807d02b21ce40ab832f0e96055409e88231b2205940378e47043a12fc07e93310bce51fc685421d865a1cd439c887d06024c5c0d8c03b0742363a09ec72f0e961cd42b387870efa1cec09e809b0e2612fc49e89df21fe45540788da2827b1cd43a5853f0a760c04832412b87ae0f64693409f842a217a03ec1570e961cbc39a856712c201f404f868f03621fdc3c3877d0e961cec09592e90d5e01dc09e83eb0bb615042a3854901365d9c93e412b8d1e05644e4942d04e651fc10e8d390f0e1df43a5872f0e6a1cec43e8655036654f40a380b58a7e026a03ec1b1013e243c34787f70efa1d2c3978739056e21f432084c505fe179c01683eb29621abc1b491f700fa363a04fc1b10fee05643be874b0e5e1cd439d873906ce417c833906107aa2b8480d80cf042a027c15b887d0caa13144c28f61008204ac05a85d713920e6c6b3822920b502d634686891e0e47cc805905d0be6107c42f409fa0ce417c3fb8b2b0056008c04f868d0d1202d45de83bd1d8a402c789905d08922c1a04fc5d71392027c1cd947f1b1d06c659581590e7237dc113823d1e8606c211ec74b085906c61138b2b0e960adc43e84c5005a08e414641598f0e1cec1db877d1ca6026c1c4874b0d5a1a841d683eb02b20da40d8887d0a7241920d8c1b104c505663a586ad0d420eb41f5823d0476056401684c5069e21f21dbc3890d5a1d2c35083ad07d61cd462281b1069e098a1c4c3890d721d2c39787350e761ce4196810301ba126c1db8c450e2612fc17c82f724d645542f385fb1b1d0ede1c4810301c2035c06e832f065a139c3c3877d0e961cd439d809b0a7e070c00a87870e9603c43da8e1a875b0e243c3877d0e961cd439d840307fa101c20484ad01c22cac1d2887d0a0214f404d43898e6a1cbc3c3877d0e760f743898389092a163a1c4c0150f120f8c2f3947f07c606bc24f87390bce0e220d7c015035d0e263a586b90d9a342a17fc389098e0bfa1bec14111d10abe157968086b313e42ce435791a23c9a077c18701fa03ba1a8cbaf1272320a194cd552dbd0c5e35186af0bf90aee15d8a870f0e2a2a15dc329002a2a34547835115060d5c5428317057615a453f86670de61d443d68a89022e2a0215dc015062e0aec53e8a8d151e31045368357150a0d4454190ff150246a4458878d267e2aa4545930114fe05540a8862103cd0aee15d8357802a2a3c5468357113e28d21abc015151a154c86b890c86a300545458a8f0e1a2a3418b86f311c65f8c1c6938b0bce2832194c77d15150c5e00a855d15190b7e2ae91ac8577055c54242a3832e608a0f4c68f096a07a2140c1932bda1d9c0ab816320ca0da41b582af0e3a57740f883c3062a27c418d8373102a435c8d48c7284ab134c6c04245848a1a0c29285750aca0a4401385bb0d3e57b425f920d0e52143c2898109022a0a0412a8450850317240c98da10edd09163c3874b097e16ec2b183a902ae4adc2ba856501f6483434f86ef048a0a4401395ed0e5228acb548d13022a1d4c925889f22260a04971930f16c90a0660f82558e620b7a122c0150f0e326a108c0150ee1001600a85810e361e2487f84bf07fa522433881610342505c41196c3088604ec0028515038f1e2c39e40ff802a50ca060cff92036091473a40ab802a04445f5404d8f1200563bd8015009a02ac3c18abe809b1e0c0268015018203fc55895df152d03fe3c28d69153903063c289111591) (ReplayFast.packedGroup 6 0x1142078cf79130e3dc2077c70518be158429e40d7846e4baa062d613102600a432b97c28167206c205408599c22b244a485e2802b16ac199832b00161cbc39a873b0e7202cc026858d0b164bc404280c5002a0da40b8982e802b174415381072d760052042c08508ce145437184c3021e0c5c2ea823b2f7503168f28ed9062d02ce0b287350eee1d24198800b0e5e1ce405980c506a61bac8a9949302ba19242b3816b1c56082a062c7350e5e002c2d58775016605c4375874906621eac321816b2266074433a831681671cd4199832b01ee1ddc3a4800b0e5e174443e82c705565eecc17400b816614ec005407786d21b6c1b6400b816615a403b872f0c3215340d880f106620ccc195874b0e6a1cec39c81710a7e055c329887d05ae1edc14c80c50efa002c70d95ff204a5c0c127869903321de43dc833b0cbe086c8f1961f115627c43ad84de801702cc0b8853f00ee1cbc3a5815501e21cec39a861900160ccc19586531df2386c1c580d709d1031603b832b0d3502ce0d880f100ee0cac39787350e7602cc3be80ef018a57b40ab846b01360b4401d816d06d213bc1cf807c818b1cec39a872f00ee03c40d880b30efa03bc0ab80c481df1d2c16980f3059612fc04d40c580ee02cc3be832b06d21cec39a872f00ee03c40d880b30efa1d2c39c80fd0e96026c2a2871305ae587ca4d807c81671cec0d88077009a1d2c199832b0e6a1cbc078865309aa1ce405987770b0603bca0881f88167055c3a583330656194c26a83312bda076c011942b001602ccb84869706ca08d42ed80c505a20b540e582550436109c6d140c5846a5c24201874b2c9e06cc062826b25360f74130425585a22232059c3330662076ca15802304f6095405c86990ef2008c05c8235016601bc013854913a60f042518e2f2c4a086a12ac2e31d16386c169825484f750440b68e1a83bb1d2c1c7800a836306c439d87350e5e01dc1958ae70efe0cc4199873906aa16c40ee827b15ce16c4af6877f0e96076c0ab802306d2002c72b807c84f71d2c16980f305aa0b2c72b81db02ae17b4011836904f6363a1aac07706561cec0788c610aee1cbc1d48ae70e6a03bca08877f02ae0da43a5898503f305b4c1741b18e761cbc03b80f115ce0ea43c383312c1a21ac63080ef8e96055c07780fd8a8a0b1a078c72f00ee03c42a4845a81e31d2c03b83330e6a1cbc39d873901e200ac0118027001603f40d883551b220684729806f07820e640fc81cb0bd907e60158333034201bc01180271b22394c1e0839923ca1e2416a81f8878310e40f38a4686ab03c407e81b10e7616d40af90aa83f3486c03e41b181e201dc199833128560cac0ab836906ca1dfc11a91e50d6e376c0d3893281fb1cbc03b802b0e96008c29f800a81e305943a580770f0a1e2c39782c705ae076c19981a100de394c35b91e51b220cac39a86530e7203c44bd8f25036103c63a580f10e5e01dc16382d706620cac39d8739009a03f4abc87770eea030431687c503f258a41aa83c10f423cb455547a189a64182316d4270c5a417a3c5c54503b51e2603e81751b1d1e162da81da8f072fec2f987811759150e2a1845a8d971574365477b8e7e4de200ac015118d16e600a85b88ee300543da4765802a61aa3b1c0151c3d1d8600a9778878b00541e24753802a38b23a3c015102d1c9600a87628e0b005465d4703802a327237ec0151b391b3e00a97fa8d970054bbf46c3802a5da2351c01524311a7e00a929c8d2b00549434679802a4a0a33bc015231d19ce00a8ce28cdf005467e464f802a2f8a323c015174518ae00a8bca8c4f00545df460f802a2c7a304c015166517f600a8ae48bf7005460145f3802a31d22f7c01516d5178e00a8cec8b93005466445c7802a30422e0c0151695165e00a89788ae7005460d4571802a32a22b5c01519ad158e00a8b928aab00545ea454b802a2e122a0c01519d114f600a8cf08a6b005457544ff802a2ed227cc01517d5138600a8c2289bf005465844d7802a3172258c015191512b600a8b2688df005464c446d802a2c2a231c0151671117e00a8cbc88a30054661444d802a30da221c0151a0510de00a8cbe885f00545f3442d802a33e220fc0151935103e00a8b348813005464f4407802a3412200c01515bd0f8e00a88ec87b7005461943c3802a32021dbc01519b90eb600a8cd8874b005467f435b802a0d6a1cdc01516810e2600a8b9686cf00545b7434f802a2dea197c01514f10cb600a8b8e862f00542b94301802a31a217fc01516050bf600a8c5285f700545d442f9802a2d6a17bc01517ed0ade00a8c66852300545504281802a29a2139c0151581098e00a8ab6847b00545564229802a2b2a113c0151531088e00a8ad8843b005456d421b802a19e20e1c01519a106ae00a8b2c83470054649419f802a2e22098c015196d040e00a8c28818f005467a407782ae00541ad8076816b031c90f407d80fa02d484284d31e5502d626b84d11e6501f621b909280ef1cd439c813100ee1dfc08180b52bda01f40a391e51b22208c03795650bda342a03ec103016a57b439a872f0e96165c03b877f026201f439d873905fa368cab283db2cfa1cec49289f1195d02d639a80770e96142c2c185810eee040c39785970efe04c403e873b0e72151443e819f028e0584abd91e51046))))) (q (q (q (ReplayFast.packedGroup 6 0x22a43c8889f0f7a435c452883d0de6065c2ae8dad275a0b7c1b983750a42147c3b680cf04261b14143881f0fd60a24a0f42c7954e045c56342c385860ad43c38abe85870ad47a59120856b0ad41618acd1e962aea161c2b5032e03fc13b88d711a603e49e28dad27ea148428f8791113e22ac2d190d7103a4eb41b983750426608215ac77f0efa0692144d5b5007e063a0d2c1a5159209deb5893f484d322ac45c90fc83c3419443381e0843709dc34341a5843603a6074815704d2069425f85812e360a84b9582890efa2a5a144c2890dea136c14e8863056a1b2c4738a5f2212298215ac4bf2f7e0a2e2a6930c8513296c538855f140a4f2a13dc55d1f8106961348197051503a613482bb01d206940cb8289064209ea144c269032e0694074828909f60a5e0b88fc2851303a41348197034a055c1ad8fc2834b03a40ab82690b260a241b28297097e1c84b9681552af605446c184a1005a1edc28c83df100606941de4297832609a4145d34704f50a2615d80e905121d7c8d2827a85130594b9840e98576055c134858105120d6c3bb8a6b032e1d7c7b08111152203a453942898512064c13493470b0209ea144c7770ee61c042c08749188e160415d8269032e3d1c088827b8efa2ad213bc8ab103a612a134c77f0efa2b22130c77720f9086e3be8abe841f000c0e2832b275624543a6891f02a605ac0b384a707820ad4b5141f1854e1f5416e816b034e0bb20f6c4952f5d04960928da483773ec479d8f4c833b124c38d85250af6310c97f819c83731e1c54b412b82ae0c5a089d0d3275902ee2e582c280bb1a1402e883f113e1af43aa4065836a1f9202fcf871ea20624758405d84661a143b540598d7219440e740018e920d7c15680010d32430c11b93a725ca01941348153029e055c0f89495005a016450f873910fa1cd4087960b070617b42fc821b08721424aae827680b30004032877f2afa4b941af82ad292a07b40ab816302d208dc13493a721861d24a93828900b253f444180ff1c76134c6df82e480b30004abe816902c61d243bf823721860a24a93857d02a6053c03281f1005a0d7c156826925ca52546dc81ed02ae4e9c34c9291052e42fcb0680bb0a0e046cab986ff0e62139408980591bae083c84987d12abd0166089857d1b721a8c07f805d081a017c02c41139b2e04ac1e590b480bf36d43a984d3200606ec0dc8b7e80bb011401f8eca80b31e6402c87a3104e214402e85231d9e559c7408e830892554202ec05f2ace0172000c27b04c2044c1af828f0e920a2c0009527051e5872000d15b00025492145c16502e2073c144c7350a1509ee34f877f2e06098408987170e92055cb41855304f6216c4548289124a54943ea868715c50a2615685031456372213dd69f0d3d09861af828f0efe2b4c0ab902d2e061a7cb418553212d044e1af828f0efe1c5c089960515a654740ab816302a602e413d411386be0ab438b8a1f0efe0984aa3858125c20a3c39a811302c605c413dcebf2e061a7cb4185530651098650f877f0e920ab443e873900160d7c38b8589055a054c0a783b51c2a0c4a12ac3691f6d06de5fa878705ee2fc40cb81b7268e13320dbc1b717f22fd412a91a9232a21045f6425585ee0954458878d27c1095637982f6841713447b941f98de65bca0dbc77d17e906c6005873c8333157445040f981f230741db8ac30eca1e1c7538cca81f32b0c0d880f9164208bc13f83b70cd206645be8353054e06da0d8c19916fa0d4c0d88b21054e2b0c13f83b70cd25a5411681b786e24fba0d8c19916fa0d4c9e887650362315433887cb03322df44bd8787199616340d9c1971f8506c63b2819916fa0d4c9e8840d03322df41db91210ac2332c18b897b032e3f020ccc0f3158503f637f862108e903ce0db889f222603ccae88c1c81e706dc45287f1114e1f6c07e8bcd05360c7413680f281fb06dc45287f1114e1f6c07c8b212bce03ce0798cd281f355f41a98b7d158606dc45387db2afa0d4c5be80f9076e2b0c07e87f1091503e607c8cda81fb55f41a98b7d01e71d9456182b9036e00ec0cc80fd036252545e68b2100c61c74156828b05120c4418c984d0a5e03ca07ccac3036e22943f88199179a227c8898cd32ba203e40d98c1c836f43c41db41b3914e229491587db0fe203f40cc8b21179a57e40a9814f005a24bc13c8c548363229c45287db0fe203f40cc8b2106ba2f3207ccac319a606fc1db86f50572075ca4a882d090a03e460e835d09522c8207cc3b701ef1bd4b3c40f3958603dc1db86f5265e22943f88199179a1c7415c86ff0cda188401d873d036a525418d893f183a1d34225835d00c648cc07c85ff01e506661db86f505360c749fe826d036a06da07bc3b70dea15343aa88ab103a229c3ed9121199603dc60e8ac301fa2c849d3984b179903f61db866904fe579c1178cd3133e092207bc3b70dea15343aa829d113e444ca278ac281e731541db91212d665c74665871b1152065c3c8910919061a3407b8c1d01e62df42e88353098613040a9815d079225ec669921b2e3103ce62a83b701ee30743a6971d1156207487980f3179a0ab407e8cd30dfe19b42f38a2b0e7a395c18d93dd0d7503f66a983b681ef0edcb8e88ab103a227c88980f306e60c6c39e870125c62df2079c3b70c1a188451d40ab8156) (ReplayFast.packedGroup 6 0x22c48c3948307e20c0424688b70f825dd440a811f0a9a0ab40c5818d021202840ca81e52afa05b44f44195843a10dc3868027085e103c34f878f06ee076438e8c308323009c21781398002013208fc027085e10dc4c78893081e07941e24097886e107c08f8407012e28041d6409782ae025a08fc027085e000404bc3db083e10dc04b83ad07e6520c05cc85d23c6047a04bc0b9081e0f6c20f80970bc61dfc21b8407252a22c487c81379116087204bc41f07b6164c0cb804d086e009c21783632186002c2a284f70ac64b8c406880f10ee1f040c58109012e16b475083a481730f6c20f80b90bc6065c23040b9883e02e4b3941358a3a5b32091c5930099047eb3a821c81c71d4c2f140b987b61a0c21b870d0ed222c487c8767004e10bc127889901520dac2b18ebd115d009e1738027080e02e409a83da81730b9c01384070efe10dc08880b906c2468c2f1819705ce3d1c9e88563063a07ac7ae40b9804e101c21b82e70efe178c088840f01720e940ef819701c60b9c8d140b9804e101c1738437022202e408f80eb0eee1a443bf85e30e92048c147869f1eb1048e1ac88492eb21d7c3e884572751047e17384370222468c147869f1eb502e6348840f0e2e107c08f80a902463a7c05c8acf004a1812091c77725c23a62071c28f0d3e3d047aa956903fd009e21b871505ce1db44598027026e0f6a013c191086e1c5409c840f0eda22cc423868501c61d9c08882e7097213b40138195075a4604b4a83010c9208ec246856d23825924690814f024506562bb91a306da3daa0c8c4370e2a1db4459884726c2178a09cc2e702720f6c6928137908e04da09cc43702ae0eb46b485e309721c544a9841f0eda4b7445988b70602211c3e0848d1209009e3b38437083e009c1d383a481c710dc2b193d30ff63492013c41f080e4ddc45988470e3210dc088841f0e2a0b9c25c802709da0e8c09c860a804f10dc20f84b90af2044438a81d901c60e94013842d0322101c9bb8683116613ac3fd851b05e60c6c74d4191804e10b421b8579022212e420f81d901c60e9438b979b007a1dfc6c588bb0b11009e21b841f0dee172c2bc81110972076407183a50e2a009c8e687f90ffa223c425874126c2101c0a1c77f0bc5038e1d3867f01c5009e2bc829b0ac61c0414c85d903b210dc20f874d0972044438a8139004e0e8c300913909da0f8442683870ffe54dcb5082f2804f15e414d85630e020a640a18407226a009c3bf8d8b0b7e1622013c7010e9a1c5c6238437083e15e4088840f26122b3cae480a9004e453c74f41438af20a6c2b18701053210dc20f874d097204443b3868309d6146c28e85e30e325a4c1f08c470c3e291c2b7820b1176164209cc57902221c5434886cf080e1db405488b70f82064209bc579086e4d842f18139026e107a09cc579066e10dc088877f080e04e41d6857723460da47b541378ff64d8c0ec884702221c5425c8d3d017613b41d2842d0746618a09ac579086e1dfc2f19361108a43e4096d2110439049e6e8859906ad04763518e8a82030ce419f8231050103d6386862681e332ac2e18cb881cf051450b40d5854e0b72065c30926e502d60cb84e0815f04cc09b8fe8812b58fc6f540938cde10040df838880f719bc200853d0712225c24c8408808b035413240438dfe16e2006c00d01e101060578392805f13d4238400d91d610642088e5080130ec49db852a800f073c003873b20c1001e0e780071f6e406c02080091cea00bc06581350e72419c10a83d9001a03049f885d928fd003610a802f07b204d400680b50b3601ec82f90652b623b12020c0430082402c6af8f60801b03a4114400995ce073c0038143030d001e80d8fb7039e00347b08093024e01040658009012a001a004ce7501823fe41068008801b073c04a80450182024c074800c808b073c7db80950e020b240228093000d025610a873920cd024e39c873b20ce0f64830400785aa3c7c0968e750196002413f8006808b37a4022804320ba402c2828303034e525c3008984801b3edc06582b9039e024c13f80c105aa3c7c0188f61000e010c07a900a800f032c15c82d51e3e00c47b0812d1cea00bc38088350f3a1e6c3e787b30f4a04040738007001a0254206873b20c21f4c112954f20ce4174a14900b22920c0c0d39497023a1794ba640939cea032c1f18195001300bc15c80b50f3e024c00487cd1e3e070416a8ff8827b058c0af813c82b7056c31942df82be102a10fc59311860ee48c98be1043e130c2888d6d0ec60fe499b86c085af08d411c81dc85a7185cb2042d18b1a3faa165cfcd0e0e3f3a105cf7d04163dfa163c4e10b922d9c25642c38dfe06c4310804c8373199c2af8e7e81d30b0c07482c727ea46e416182cb02ae43dc0dc42cb85860b1c9fa815721ee2a52163c6f3058603a444f88a922261e4416382cb032e15745988ab902ae2a6c98692e3053229ec3808c4485970b1c16180e923710b1e44f90d705861d2c8d49195237a0a241638245154a2acc20185770d262ad416584972bd616a455497f5070213341c885610aca427a165c89f21ae46f48d482c3232a0a241638245154a2acc349857708f2526420180e90e962ad42d48aa92fea0e0426683910ac260e40da856502ae0eac84283692bf2208497942c7858e2aba144c8ab103a)) (q (ReplayFast.packedGroup 6 0x20ffc617000107ee310800083ef186c00041f18efa00020f5c787000107a635a800083bf1acc00041c98d5e00020e2c6ad000107063538000834b1a84000419d8d3a00020cac68f000106463468000831b1a2400041898ce200020c1c66d0001056631280008287188c00041398d72000209bc4a5000104b624d8000824b123c0004123893e000208fc6bb000103b637a924a81d7287474440b382be02ca00fc551003d038e2a7886e80eb01d40f440b9865603b2036c06d0391023e1a981c480cb07ec226404d94c6183a025c6e30095009e109879f04261fb44028341046208cc1434021af9a2202000c027032e00842ae86f30eaa22ac40e800106e60c6c1ba827d009a01940b8877702ca3982032c04d00020084013855d04c2013401080270aba065c0b1981e809b048c0134001811e0084013855d0de61d544548791032e168428d85a300ca164c0f0804d0042009c2ae86f30eaa22ac40e819706ea033c1b9821308f2147c290851b113e444c05c89f313de35bc40280e318320004075857902b2086c1a98b7881c7084c1a082310466507a05cc0270eea1484010855d0b261bcca3a89db13ae35bc0ab81a5100a303cbab95d1064d023e0108277004d019601397c70041009e032808f004e008437997e1004246f4458878d265e2afa032c065011e009c0108f4b194d025e314938a811f055c0138065011e303c38680210de61db4458878d271d023e01080e92e260082042c685187a03a2032c065004f448401340658042009c7a58065010a01a6458878d00d1021612285b280d34fbc074406580423d2c01382450de615e4af182c118322de41a982a70e3614940e28125033a31fc2d780e8804f01a401086f3010a30840138b250172023c564828f2e0619a4444846920724094453829906b6060c3ed832b00ca0b82047c097004e2c9404780690042160c6448293159102e6042806900421bcc6108bd30172008204bccc7010a30840138b25046623fc0104027810a3084047802100d24e9444f80970de6009c657971b17a602e6bab8ac8804f0214610808f004201a49d2889f012e229c34c87170e7e12e487a8bd306c65c24644802718b64e041f7844f19ce56142118ad119c1009e38b83632e123224610889f222615a45649063289e0d6c14c81f7004d025e0428c2100d25994663408f810a308403480211a1233ba042c021010a316cb8e889f235e055c43f8cc6810b0134034802102ae331c9d288ab103a227c8d788a70fb602140008bd3011e0d845928ac92e0619a49ac822f04920c6c18e81b517060a9c5f7408f8e2e008407592672a3a3222042c0210de601a49d288a50fe2023c09c8bd320c60d4c5c1829b063a4ff48248085036a1ce4248408f80d201343bb8361051e5c0c81c40698042155c663815718425c4c56440278b4e339a010c027075a00841ed808f0bc61d4c05c93928043023c2f1802700d2158c04b8001085e0c74071816500421d4c0f5904881c7038c010c09706c2103c000842f00d2158c04785e3032e009c1d6874300421d4c25d93930df6217474387c3074a0634054841f0b0a087a071c0690ac6025c000842f063a023c2f181970042551c7e88fab01d61fdc59584b30e761f42034c08f0bc6009c1d680691ad2101a034c2a706a61c040a9814f011e178c0cb8027075a0084390800125ca1b4c0ae842f1206103c3a9810f272621743e1881d031a02a420f858503e21a7c0344097809a023e3bf84070042009c1d6808f0af6236420f408f8efe101c08f83db01c60084292871b004e0eb4047835d085e1c3c0968563054e17441a981c5096e04940ce8096825b1dfc203888111661fec38780e30042149401383ad0e860a6cc2c82f103b20424b1984b70a2e1bec216937b0dc20e92047c0e3023e0f6c11b80210a4a15bc9e88563011e10bca2f81692155023e3bf84071c0e009c1d688810e1e0a6c047411f8efe101c01395df0759038e3bf8407081e4eb44589187116a458c34280210a4a15bc01383ad10fe0c0410e83ff23c2107c050857b07f21234b5a959f02c2110204bc953083d023e4af88b2804f023c01380210aea0132047c0270042023c2dd804c811f055c01082a10ac6009c203808f083e1a0c44883da811f009c2038021097e230c1d2815707b6465445890f9011e0a849718562811f009c2038021097e230c1d2815707b6465445890f9025a15e2013c1430042065c013841f21fe160425f8dc3052d009e0108581097e009cb958300804f111c0cb859300421604206847b09563f94392874e8043023c1ed8437012e0eb408f84070042158c14e8e250efe038a010c08f012e047c2038307004e10bc39187490e02008427b411f812e0eb404783db086e5ddc09b4097886e025c203870d011e0f6c73c821c812f023c1ed8097004e10bc2c1877f2186178c207819726a20872047c08f02ae0eb2047c191004e10bc0008407023e153421b870d097a025c3b69775116a22cc45887d722c6211c8c394830c7a18bc31a83f10602123410e81950382103c34f91e10142062427683a31a52023c12541c18322025c21b8027085e0004203870d0eda22c48c3948307e20c0410e848d07da5dd4436811f0a9a0d74abe93d10dce05b42b186750872201c21641958322025c21b8027085e0004203870d0eda) (q (ReplayFast.packedGroup 6 0x99ca9281711a190bbe6378c79191a5f8425842658a9a026c1a18b0081af047405b91a3017d02de08e803303e20acc09581890e9a099406b80b725c20654177811f11ee053c02542b3862e1a8c133c09b0686425a068c11d01a104ae0c4874d041609143e594f7070d04760f8858a81a3065c1a28fc2817f377c1a18e1a80a308ec159937e8067014401981eb03e21d342c583bd0256108a028c0330e9a07ac0f887370b3a162c1de805102920b148f29543070501462c58317023a025c20f805100aa0c641338e36815f0c5c71b40338e9a07ac0f8872d0e661cdc39d859d0b12506488d8dfb07c602bc0f581f10b120f8c068874d029e0d2c1a692d107c23614b058e2b09920d6410d830d005602fc01981d11ae90f8e968840e85ff47c404b42fd8dfe5ef217dc3e304510be6074822685e33094be38c1285231d341ae88db08621f72145c23d2da209ca125c4bb0a9e1972117c54b30b215520dbc3db08961a2c04b40ab8b2606dc0778451032e08bc384871d0156210a117c593012e03bc2c981971662219441e90c9058619ba0dbc44d012e11441db92cf10ba478c0db83b680871c0402141b7acea1002076c15f0eb9025e076809703e2225a076c0ed036e055c1178097224108be0f8809718be09dc62a40ed812e448411780ed099908be0f88097134e26ac38d968918aa07ac62f819701de4fd44548791049630fc01385a10cc2146c117424b8de607c404b90ff051605ac14f829d02e22eac9d58b5c804f065c9fa88ab103a0dd41b988a90f22227c88985a1004e2282117c2c318c503b60f880972f8e317a04bc0ed03d60a440748097045e2bfa04bc29101d203b404b8d63045e055c57e40ed84960a446b180ed012e055c0108ba484970a4404b81eb02ae3d2c62540ed83d6025c14896fb043e055c07486690496358c5a980ed18b1092e14880e90cd22d440768c4e845f09a43c987df0cd21a149d6827f045e57543f2922d23c222c412595670f1a1e9493687c92a19025e0f58096856f1bcc38684b923b9025e15b8097099a0bc417c82a10d460c5c152832b0dfe1ca410d81fb01fa350c2938df50c810be617886ff052206dc15b8c41012e13343948b530de6157417c86310526227c5ab867d0ed50be69fa829085e3025c26682b7036e0be4150829104d2478c9d888b10f1a49b4178882885f30a440db8c41261e2d5204bc2910de606dc386876d11620d2404b8a9c856f0be415d81b7056e0a4217cc1b718ca0a42178cc570aa6313215bc34904d222c492b429185220adc17d82f1048606da178c1eb09ae055c17842b785fa0be423481b7078e0bfc10f82b70cfa1c2c529446983d6135c0cb846905fe55f41ae815708d71a8c8f6446983d6135c0cb811305210bf614882fd0542055c26681b70e1a39e217ec1eb09ae0bc66b482fc808b072402241cb8e02072c178446783ee1c640d8444183121102230c22b0e7911560fd8e5c824f2eac5f28bc111362eda05ec16d024e02f21e5c737079510fe0979522886b468c03b843506264b846ef427184e234dca08843e889f196c324973b11f1112617381f70e320e8c51f81b085130a249fa444789a63b3a102d537040a50fa21bc16d1afd10d61b6842fab4e377a013c5210a3e11fc0134089884e0b6a043c0892b3a021c1ac442d86b62662213c70105ca0c0c149835f072a0b5a211c6a3212d107e0e280b688230d6c832440f8b16377a044c08908aa5672205c34f03864ed413940af815e23f47d944078b1e377a099c55b036d04be38084f309f9032e6128bd72d1e2b32057c133025202bc0978d951e9e032c78743f796be2d842dd8b6286170dac1b4830b00010fd60da803b19c90fbe200822904e6244414843e3ae9615521efc4bf2e8251c2137c26f05750f760928e9c86c70d4c00182f302be4e543ea873906c50a2e14590fe812f1c342ae80972f9d0b8e5f782e287b706243e583c886ff076410642d98afe05541fa41c786fe0b640e343d9869e0c743154001aee600020adc15b00010b4e169800080b3016400040fd81fa00020f6c1ed00010f2e731800082330464000407780ee0002107c20f000101d603a800087930fdc00040c381860002001c003000108ae1158000816f02dc00040b9817200021e2c43500010f0642a800084b3096400041cd839a0002025c04b00010ef66d7800087732d1c00043b5b01200021d8c47300010eb67928000875713bc00043a9939200021d2c9c100010e4e4c98000871f55dc000438b9cca00021c3ce5b00010e0e6e0800087032b140004377af0200021b8c6a500010d96723800086c737dc000426784ce00021b0c59f00010d7e487800086b31374000435789ce00021aac6cd00010d1e6918000868314dc000433b896a0002194c4a700010c9e1a3800086433c4400043199e2e0002189ced900010c466bb8000861318ec00041ef83de0002181ca55000100ee01d800086035be400042f78db60002031c06300010bce4bd800085e355bc00042ed893a0002173c87b00010b964b1800085c7242400042d5aeb60002164d64b00010a5e31980008527233c000428fadba0002143d647000109862eb80008493175400042458ba60002112d5af0001013e0278000843f4954000421da3be000210dc5e7000108569188000841b49ac000420ba4f6) (ReplayFast.packedGroup 6 0x3b440548c8d00ba2ff205fc171015f14ec832406f83e2055c2bf8edd01b90116001815703e21a042e685f1001a0dac0228cb3184a0bd43888bd709720e5c5c38a272a69011638581f901d10036001800d006f055c270400d83e214f4256800d0d8e39a2006c1f10a7a12b419b868505f6003438e822904fe08cc19c836b2cad003614c81d2800707c4006858b006e00cc04a8045143214f46658a15196603a40018b870dea4aec04b81f10a7a3ae40958c8c80071d341a9808f00060c1483b8f6520f6479481280cf07aa042c1418eb909110116006804500de328420a8aba80df00347a5804583e200dc04a858b0b92137c38684bd008a0d4c0478003034236448f2806f01a60e0c25894090a9a035a022c4df0e1a08a40c9804525ba3bf404b83db095901162a584df2ad2155419a875f02220c747af403783e200dc791853c806f00dc7a58ca1182a46f44588349056900de2e484df09c25ddc451400d801a00dc2e4804509c202bc2a0821d096244041639371043e1552057c4e10cfa1c2c4084045806e1724057854b0df60112057c74d09761c6c38085d1054e0d4c0ae81070986054c299807f0a821c2c96e8953012e0924258407f83e208340fb81f303ea0db2022c2290a961d3425d80450a82173433e91950e163b9431b88b525ba0a642aa87db22c6025c1ed84ad07fe4314af391e109620c6c33980a1024a03f437f8420808b083410e81d9096246a41ff88b3095a1fec10f822e806f1bcc7a58abb0cd24cbc925889f198a435c10e84f0801b07c438d853d19965a24612874d01d219a430a8c8d03220874675800d0e020a9c083824900274bdc04b400d83e214f42ab8889114a19a43a684bb170e06f43bd8ce517ae060c37f830f07d60fb401b4009aa46377a003c73b032207aca0c911b1bf6097404b800d008a002405780071cce01fc71b8171039d001e0f58ddf25e61ccc39681c508b24a2c20f82e700260d643218355046a076c0b88006802719643a586d92c2a1eac0fe4009808a07ac88d94190e6604fc6b588e10012004c32640af808a09740f5911b283206440f887330e5a1cec05783e51cce5b24b11954f038a0a4c2438477112a0c1c10340af808a09740f58dfb03e21cb439d80af038a025c05f830d1c3a3a2c20c84371c3502fe9459717040e121c1358306815f086c022800d04ba025c0f5911b2832064439b872d044a047c18c80550c8a039c71b83170a7e05c44b98d0a808b1cb40f58dfb04ba00340f8858b241e064402281eb28321cb41f2881b2d92190401d83a906aa0b343b84045a2361cec02283e908ae14ac0bb81450a76055c2164045812e14ec03f88cb019a00c61b784ce801b097404b81eb1bf6446ca0c819103e21cdc39d81c9027202bc2c5920f008a0e94201859d01b60ddc74980c901ce553c4a1877108ba1f646c98d7b06b605c41eb8217057200c400640af8272072412e81eb1bf650640c887330e5a399c00480af27d60ec41c080bf104900260f581910e6e1ccc396813f00120312057c0971bbe10bc12d85db00aa02ba12ec1eb024a02041de825d1cfa05bc188425d83d60204105830906420fe46fd81f10e6e1cb41f2852b027e097421a825f2a550206190941903e2162c040826684bb1cec0f8832107f207aca0c911b03220e4c12e812503121ccc3968e4b0db250ec28682450782099c2c5425d831201dc4a1836b0dca0972183c6e506290bbe339866f0206007c0e142b38a9624441a7418783d650640f88187012e0c8404082670b160842133c3f9024a06240c8874b0ad20eb43748311309e58b2040c3f9064204940c494190322086c01d83950e5a08442c5920f074a15a41d689d1010206a40ee4211841609149f58e0a830f07aca0c873b081a061c0c1821b0076383cb28881b04220c1c0f59419030e060c01d840d0436383c40d83e5266237ec88d81910e96099c30e82b30ee21cb43f042b38e96553c1f293311c1e064439d8e67064e4dbc1b88e6084cf1d2c404421183221d343ea8d4707d5061e20681f103d6146cb648259072208440ab818684b319cc098866f0ab62c22108c40d03e207ac6fd873b0a360e440c3840304220964270844d1612171a12cc3910e9609640f882671fba3f1c29c8369123e0d6c7dc42678dee065c29e84df0c26610c25c854b053202640da8bee842307c420680ef0ab613842ad84df0e1a1db445890f91116084212cc1f1209e3f6c1b79085206209641b54187862e1a8c2c590a28293061c39d8149030e09960f88368830f055c019414983e2061c0a483f90b26161c83241498b2609940a490631f6e16640e7813920bd061e2c981f107fa09941be8149027e061c12a982f20c61664a08812520bd0996a0c852b06ae0f9408c417d833609fc54940d181be034205bc0e1016d048e074822281ff100413f846281af1a8c0c48e9503f60d92068c09502c6025401981eb034205040b28dbc816f04e404a81eb0ca206843a6808f2ad2059499a81a501fe058405b8163291d02de0eb89d102fa086a04ac1eb006604740f882b3025602dc05f80d7079209940688137024610ac358809b27920d0c04a40d1823a07c401980d1056604ac132931305de035c1e480b7017e549477588c11e72134c1338171309a4f246ac963f1cbd099608e81f1006602dc05f952504ca)))) (q (q (ReplayFast.packedGroup 6 0x4fc15881390086112c260810b03d6000c39481070976025c95c885900c60a440a2829b014a0444112c21d022d018e08381eb000612ec1588139012e4ae442e881d032e0c6c1958225007606d4a4a828306f209f403142b1820e07ac001854f0976041c298885d23c659d4085429b80ce21fa141c10b0cd605143f296910fad09ee13d827fa242000a13dc135020d09b637886f5013d09ae2228dde8473196411c81a9021e0b3a07ad4390ca9036e38780f4818b031404f95d301b50176708815f045e099488d805c84cf0e4455441f183e20bba12cc1f104b103fe0f880fe84bf07c417840ab83e202aa021c1f10085049e0f8812681df07c4077425d83e20b4212dc1f107dd09560f8830a846b07c416140f183e203c2049c1f1012501ee0f8807a80ef07c403b423383e2095207cc1f101f102ce0f880b2845f07c416f422983e22312112c1f10b7101960f88064813707c404d421783e234fa10ac1f11041083e0f88676840f07c42c741f983e219ba0fac1f11825079e0f88c7683cb07c458a41d383e22dc20e7c1f113c507260f88c04837f07c41b641bd83e20daa0c9c1f10b0d06360f8858c82ef07c45e0417183e2260a0adc1f109f105160f88462827f07c4228413983e2113208bc1f1088504460f88408821707c4200410783e20eda07bc1f1071103ce0f88b4c81cf07c453d40dd83e22ae206dc1f11855033e0f88cb8818b07c4597409f83e22e2a045c1f119ed012e0fa820c808b01141a9820e808b012c0f882a50e0215a4280858f03b60d841b58045145a54d2025c08b03e21634001809f1ae202e4162804a813f07c41b581950e3a06243808642811707c42c68e0b013e50ec195871d0e02022c412843f08c1027ea1d8189032a1112042c1e703be10a2034c0e90cd2000c03480970abe4e0c44f88a921ae444c3c88085013e44240f895d11809027e37a80c4810b03a403480970006157c9c188ab103a227c86b88a72456065433486f5010a57648ca91a9032e358c45086a906ea11e4241848104fa0ea404f815703ca31f204fc941128a027c137408583e203a403480970006157c9c188ab103a22a43c8819721e644245db81572afa4e9c0b182d080d303a433486f521e2227c86b8069010a031662095d9232a307c10f91a9173102160f8800301d201a415c835b21e2227c88991af032e5744042856906c2076c2c7800504f502160f88c0524ce03ca034c1f101d243c444f90d7235e000c0ab82f707b60fb403490e101e501a60f881972352358c1a8404b832e365201bd6c9073e0e84a4d92a511b900363a5871d0dfe12fc6d8893d12ae0ac416c400383e2003400180370e3a087c025853d0a820314339818302b6138404280690a9502163a58195117e131416b8084818b07c4025853d001a00dc10f85410cfa17343a0871d00061d2c0ca80c50e02055c19582a1117e138411484c5232a08c433282d7116a22c4364826107da025c230963b030e12c2062c1f10096152c00680370006055c270853d043e1504034c2010451012e0068037043e000c02582a102ae01a406284e3183e31045c040c583e201a401b800300960a840ab8b87184a03a40df86aa80d307c401b800300960a840ab80e900d22e1c07b8c2480d303a4334800d006e000c0258157043e01a462282990de65d1c9258c1e80d303a4334800d006e087c37786ff2496337a025c1f1000601a40258157170e309407b80e8809707c403480370e3a000c3a5800d032a22fc25b84c7098a0b5c379804b012e03bcb8e88a5107a021467296af301902163a5818308a60faa034c069001a00dc10f91bd195900de0f8800302ae00dc29e855509c20314440403783e2000c0ab80370de602140678c252dc632ca067c00302ae578caec8669152902160f8800302ae2e7487b8bd680bb07c49688406806f00dc02e800301d202143808c4505325d1a042c0370006017407480db010a602c06740db83e200dc02e80e917ae2e1c90886f510161fc406d405d83e200dc00180e90cd201740ab821d184a307c065c6f3249501760f8803701d201746128b9d01962ff206dc1f1063a0a6c13683f527f9033e01b80e9019e2cf45d8935521e1033e01b80e909ca000c29682c107ee032e37985ae806f000c01b81f1066e0da42aa829f0a7a000c114944f23c622e49bb84b1019302fc87f40c5916243e490882288153061cb5140858f0232146e68bb1043a2f42022c1f102ae0dac219400d815201140068003018a105c0f8808519d5031600181570e3206343a580c5030607fc06782150c061c04149961f084e0c0c2b483fd010628b41508d5b087903160f88003001a02a40ab80c519ca1bc40648727019503260f88003001a02a40628157184a03a46728795170e1c041b582e7041a07dc0d8949b229249440468d651aba54d439d80e71c190316342808501d20ffc06281570191033e37f83b881932ff408b8c08818b46f438688b32de6211c37786bf089102a6022800d00062c8c02e819b14ca07c45948c3d0692518c4588117237a2c3a02ec15700050116001804500ba01be0ab819a80bb07c4022800d1652321453240458006055c02281f106d6000c006806f25c203140548ec503e20034001806f06d64b8406280a9017e01740b4808d088e3a3a062c1f1191a43dc5fe405d83e2) (ReplayFast.packedGroup 6 0x22d491593b50356065c08940619ac601841408063836e11f4137406183b2093c3a382ad062a04240cb818f04a20af202bd195116a48ac459870b00ae040c1008aa880af4ed4113829d12bd0146197819f0cca015c02895df0b81015e2fe90e523c20fb41f980a108e217ba028c29700970fb412540299ac60cb40148d630446031c91f8871276a1824327886d235e06da014cd63183e088ca2280c6804b00a4012856a805b2ddc6208c1e805328340148b77199a375455e40298e1619f498e84e316e90096205946710d9004e0018025005a00342ae871b0096004c02881a10a220ebc07080d301be082c072802880a3004c0018025005a012c38d8a57041607b404b945d00a2038406c8e3680a3004c01281a08027000c012802d0096004a016d72d0059012e0128317068e012c0fd82ed2aaa0274147404b800604946b882450625004e001800d21fe1f1c07c8125002500b610e871b097e15fc0ab90ff1dba143c0aa8151075e0ecc0168ef9025a078c03080bf00ea06f2012c025007a15fc1e981571dba045413290648087526c52388dc807b03e4001803b84ee0032014d45d106d009601e809700ce00f4014803b004a012c0ab807103ae003413680730742025c33380ef0eb22294021800d018a06f41ad92508087025c30681f700860192025c64908061d2c035807100e606443808333020a118436f871905c207440158023077e02c40e28470804b01cc01484030e9601ac0c883eb009601440478333020a288c36b8f3d03be07dc0128f1c80a3100c0c8805113120d6a028c74b007a06440358029012e00ec03983a108060fac025861d02ae06f4b1f905b0182099a025c03d005200ec03880568077100c3a580730322060c01d821b07d60e6401281a900e22024047823e807b00a40358191031204941fc803d0e9615a4b61826102ae020c01d844e807b00a403881250312000c0c8811d0592082c6b8864b075100a6001800d005206243e58125007a012c07c8d9f04bd012e0c4856902c25b0a01ec029024a062401e85692d8605b404d403d80520fe409281890006085c01e949b07ba047477c403d80e6086c0fd9161038e0ccc01e402980e6003404b80ef0cce012c0c1803b043607ec1c696232a9e4cc4028802901f2085c1f8847904a61072014c07304360e64014803b030601c400585db01fa351c090814c80a301c40c8814702821b4436b83eb1a8e058c19e404b812e000c006806300a2033c06e980d3072012c30681b50dae288a033c00d25ee03e2031c097001a002c19980f915d203c2028d7c70019012e00680cf07ce074a021c00d0e7e603404f80cf0f52022a006c04b03f6042c0c1800d02b607ac0018043027248444059113108e20541328197245e5b5c18d827d01fe065408f805126c204fa028c1fb0dfe0bf46a182c51f6d010e031871b03d6000c025803b036a060c006815b00a2052c07b86fb00850146031871b0096086c37f803b001a056c033842505ee01dc0a280ff289a0b9402d8051022e472c798406783d6000c0ab81070a9e065c3a6804b0dfe00ec0c1800d00ce542c04083531a8e22f4124825c8103012c01d821b072a018c3a681fb02a6053c016823b292601fc0d38249022e4554495406783d6000c0318157020e065c02581fb05fa146cb6c406383d6000c0cb800d02b604fc15f854f02ae041a025c04b021607e42e5800d02b602240838063027e12f404081390dee59c2031c089020e019c18d804b001a056c38d81eb0006018c09c82a712960d4c06a891d02ba240c8a4816b02be153c0cb81ba80c702240fc810b001a056c908829f1016203c42d8107041e1bdc031408980ce0c6c0258701021607e4006815b0e96055c132813924222034405911324562054049871b03d612fc32a845b00060aa40cb80a5011a04bc1198f0d2ad2057c0448d38814b1bdc0f580030e36042c332800d036218340ac81f703d2077c2ee91f103fa0324b6b838d012e09c407f4093801a056c05d813e8103023c04a81eb23ca0d8a033c1eb0006042c033813902ae041cbff885d103a493a033c1eb00060034917815a80c707ac001800d02b65b4425d811126ce0892025c1f9001a056c07b80930df207ac0018043863a16f49fe400d8086055c03181eb0006012c033813900860a8407b80631dba5cb40f580030096025c0cb8fb7001a07e43f9810a80f715fc38f4067830e02aa031c27f00c604fc088804b012e010c3a58c2d03f2060c41781170e4e0a4c0ff86d506020e3caa785eb1aae5252031c1110096025c02182a103d601ec033811700c619fc2e6810b01ee04e4ba2880d2ba1019e0c181ef05aa07fc169954f20a5018e02181eb0542012c1568db100f5012e021815702721c742b4874b00960d7c1b0810b03b605e44458545101a22fc915835b1dea03dc08581f90126379447890ef09b23ff2025c1eb0006065c02181570272051402582a117fe03dc3df81108097010c0f58157037a000c0cb856900961b54b958207010204f411782ca809704fc0a2804303d6055c09c87450e3a15a403180f7053a22644058da9022e07dc02581b103b6061c103406383d6000c09f851d0086055c0de8197008a03fc00397b88087041c13d813f03d6010c00182b102721d34187810b00c60f6c12481450222019cb68406384f6)) (q (ReplayFast.packedGroup 6 0x3400d80070046119c03340238e1234bc0fb81b080371d2c009891f0006009400b80970ab61c0400680230e3207dc1f081b10532146c00d80db004e016200dc0030ab64c0400d82b7113e2eb4afd8bfa80471d2c009891f0006009400b80970ab61c0400687411a5e00a437b86630722008c0da802b07c20a6401881b10a36009c2e784b90f0500c60018025002e025c2ad874b0026247c37b8663072218342ee82092f1e21b488980508057002c36f944702d20b82011c3d10bc249c43b04013804a005c00585490026077ca1f80072f3d004e0098025002e486c26280970016008c29c815700620814173802b005100c6001855b04ca001c3e8807d02e600e2014c0030ab60034014851d026231c437987ac8057008c29c81570026009400b921b0006025c2ad839104ca4212011c013004a005c90d809702ae008c018802b0722421a018c4c50016081401881f7000e50fa018d5532f8250fa015c2750006156c00682e7076a00a428e81310f02302a014c00d04ea1c3c001802700ca068a013c5e90005008e0ab826500271b7401584c50dd612dc0018025002e025c2ad870100161d2c00680130a722fbc30c81b5229207440d48359041a118428d97c101320ed4011801b12d204c2011c1a3004e323a009c023002e486c04b800b0006004c01896a3017207a446584cf006e2c6c9d08175005100de05c84c70dba1c043a581a9055e1184a3d85430f8d00c600986dd001600c4a9182ae8063446c39b801300461b74015801724361bac04b800b2bf2288c03c828d0a5618441f48031119500ae0ac94191b49008e0ab84c70dba1bac00b800b00564524219831500460744038811a80471b74375831500aa008c0d4963d04a9005e005874b031215a41fe8157002e00ec38e891f098a0eac0ee807300560d8401b403b82ae15a4001803b2e5609941038007024a0a1c0b087d0807706242b4801702ae002c37586dd098a07741b0807300760c4402e40738f6258b4a1f406f83f6086c2629651287d00960fd81cb004a05e202cc5fb09fe090c11e40278de6489a012c0270dba086c38c9161125a025c001855b004a009c38c8709001a305c0ab805880cf305c02cc0030a3a0164458919511022eea02cc51d21f21e34b8e87030b8e00f69088262804f00940fd81cb043600340018235084e146c8b08d2f002605e449681ad012d00960fd81cb0e96247c009c4c502f10036001800d004a1c742ae86f327ea229441e8013007a1d2c0058059117e12dc013821b241603f2013c00d0006157437993f5114a20f43a588bf096e207c26281570e02002c5068067039e03740fa80270eae079c0f28403000e0b5c2304067801a5f1c0014059801a000cbe38013007a074c02c815703e90166006800327ea227c88995d101b9004e01e80250542004c07380250542004c00680030aba055c96480f28027003400193f5113e444c37980e92ba20a8c037800d00064fd444f911301d25744452855d0fea065c00588a724561bcc034815717fe43fcb968edd0afe05c404b863f02d63ea46db801304f23964191832508aa146c0488fc51ae60f5c9f840258006009400697c727ea227c13b911301f2055c033403b83121d2c005856907fa0b841c580378682020a012c003004a055c0018197008600ec37f84bf00160994039816300ea15a40bd8097006e01648854075801a01ac00140738006065c021803b0e020d6c1194043ae5a3b740ab82328077000c0cb800b001a00ecbde8d430a36010c0ab826500d7157483140438006065c00685690372025a01dc74b0c1a1cdc0fd80430ca604ec01d856900d500ee0ef860d00061d74035816d0075010e0a181f703f61cdc0ef860d097e2374021838500d615a408c406b801a000c04b82570451019e0bb80dd242207d2032c6670abe10346d993cb08f6229c44f883321ae2f0c09381e721ea0722031c00d0ad61bf41254061801a092c1f985ef0c7213fa02bc00d0bf60ba42b94051847a17ec90884fe809708b41af403b888210e41fd9554805722b40bf8d1680530dbc066401f83d6000c00f8025807603e200fc02503d6000c39c81f702b207ec39b81df003e00ac139804b0ae61f541a98028809707dc2b5867d03f6070c332860d2e9616dca8c862b10da0a942ef81b500a20bfa015d3f5113e435c889802b06a6465c9d88c1e80570b6c014c16b01d9007e0fd801f306600a40fb81eb0006358c012873903d2077c0ce860d041e00ac0288299054a012c15d82271a2a2aa2025c695009608c4121833f0c9e09d4405870b097645fa028ca2317de0ca2025cc1f02061c2c33284bb0dee153c1e68465264e17ec14c886d07f20b8a015c09704b621cc0f8401f805207dc0f580031ac6009439c81430e6e07a40ef82a90056288c1708bef05ba05d40bf83291a6a035c075809704b601441238241003e216447a8c1e805706a401282a9005607ac0018739028605640fd81df0382101442d804b11ee195c1ce80511cfa606421d818105b5014643f8096809707ac00186e3009608aa014c02503d6000c3958739028607a40ef87d50ba212dc0b5816701ae26ca012c1eb00061cac39c873103ee07ec0ef819d038218340128d630d2a00a433e870b232a22d445888b72456458c43b91870f8217d42fb83a300a2015c0308063232a) (q (ReplayFast.packedGroup 6 0x2c0048701000e1c6c00680130c1a007c39b81fb02b207dc3a584bf08b61184116801122561e9c16d4011800e1c6c00487010caa0a640068005183e605c134400b8002099400480070e361cec0058331031a382c14a851309860042009c00104ca002438080070e361cf448a916b002202bc001800104ca01ac0024011800600041328005031a157484b97bb02ca377a000c00500121c04003800305420cac00f8d430aba00040228317031a41f2000c32b0e02350c48a82a505ba451c23a821d000100160048701000e001410e801105420cac152801f08ea350c8a382dd122a000600a80130a4e14a438d833b04720004297812d015a005c1e540018a52149c19d81cd00da0864b6480410001005e096821501850056380832b08ea149c2948d43043a0c4c19d8013837a2dca008c0070012001400880130a522ffc00f83130a4e02340c481910e021c6c00a82210dca190a00ac12507f20644696802f0421004e0038bff003e0c4c092870100065ef402793b9008e00543e84011800e0024002800f012e0874006800304b624442b9862b24e615aa007c7010e3619542bf82a902f20ecc1ef4005800e003c25f80090e361c0432a82a9002605e41bd856921da001422d81892e920aac0aa80850006003415082650016065c02c8ea51f56014c8d4803f0146029c45888b721f21f040c581090252005c2cb8647044e040c024831f021a45243cb801100bd005e32a829901ea012c08040138006025c2ad8097001a001c00780090542000c9ef8058801f00240068003001e011404b825b002624441e14013803e0024b51851b001a000c429824d0ae5003e001800d00ae003c8d488b121f2461cb68862b24220a2a007c00d00060f0c27f84050496479c42d86350b6e0a2a004c00d0006065c0078269103a0dcc1ba82130012004c00b892312420a246d68021050a148428f9158802f1bd40038003032e01ec034819b05460be2004c013001e0024001800d168a065c16086f504d22e6c40e8375051219a40be924b043e00b2009c00f00063534006400f8026003400780090032205400b801d0006003400381970086006a00ec39b04860cba00dc88709fe1a0c10182ba802f000c1ec924e8027003c004800d00260d3c1e3860f043e15ac10082728027000c0038013032e01ea009c00d001e004c8d488b121f2222c971832e802744142f7846d053a087c73d867d08dd003e0048003001a001c2b980b50b821d2c00584bf1272191c03d85fb235222dc3c8800f0a361ccc37685a10b4a24f42a6813308f205e41d6966303aa02f2007c00d235222dc3e088b51056001c25f80b500061c6c11a81032f42025c2b4972b000a062c08488dd29360e2c0b386068013000c0068d63001a577c001800d080a216c43f80970a5a007c00380b500ae08741898c1f04fa132a003c00f000e00243518097001a4f2c44f90d7237a003c00680031ac6003c00380090d46025c9e5889f21ae00349d6919511022c340098ca4801f002404b8007001a000c00789110ae1003e006870d000e000c00486a3174d002600d8007001a000c00b8009001e1014425801d00ae171c09283f92232085a00ec00300360034202884b002e002400e82e7043e0e8c06d876d1162445c013401d8036005c00e802308bd00760068003002e19e43b688b10036009401380350012005c00d84bb001a001c001876d1162009c007854f0496147407183ed003a0e8c23c821700b1009e87c803d0c4d009600680070006005c33c876d1162006c25d801f004a153c1e78e8d0be602a41b340258036008e09a80028037001c0068003002e003c00f85710ae61c34309876d069e22cc458884721f209cc88b9211074618ac17396a30ad6061c1d383c2802f00240078007001a000c2ae8d63274a227c86b93cd232a301c65287810027087c5dc4009800e004c0c9800f031206f47058009034a021c09b826b034217140a081652155002600781bd000e004c0c98003002e011c9708008802f001c009800f032606f484780031bf642542ca81e08027001c00f8003024a0c4c08e8d710489003e003800f023a04aa007c189000e007c0c9800f032a025406880b7023d003e003800d0006003c7a593f5113e435c9d693cd1619003e00686c3000e00cc001876f1162461c145800f0c1e5b44236400f800e00343b788b3108e22d48b18193003e000c91681d9041a19e40318eed001e15c4c0285f2801f147488b90bd095e003a003c0070e3a000c01180b30026005c00d81650365006e005874b01f6076c6de87370b3a006c1578184802f004c01180070e3a151c10380170a76064411a809b29360f140b083ad08e20e84a4280ad1b0d004e0ab801306b5008e0ab801306b6008c00b853b045e368a011c0230436000cb95906d012e156c1c8907d02d605bc6868e770a36104c20d8db304b1008e00980070e3a1d2c36a853f0a8a06bc83e87ef0ab208ba003c00b000e1314011807302ae14fc2a28265210e425c83284d902d23cd2011c0070dba004c005800300de08d42b481af0291006e396873307c1001e0ab82650036001c0118dc30a7604f2011c0070006099400980230a9a156c3e88125012d008e1ad84110a76418a00dc2650026081c2084017800e081a009c1570e96004c48f8003004a005c04b855b0e02) (ReplayFast.packedGroup 4 0x7ac0008003001a001400f80091ac6001c27282b5032e19a413491db103a0dd41b9827d063615740cc88890de636b40108479113e1d4428d90d705fa46a43b787bb0cf6047c0c48097009a0f9c0078b3a8003000c00680050012358c0038001066e1c6c1a9805b0ba2157415a82f302a6053c08781970cd21d5c7e0807f0de600849258ad68013002c0048005001a000c1398197001e044c307400f80020014abe835d07b611aa004c005001a000c0cb8013001224e431540098026003c0018197001200043a6800d127214d411b806112220042009c0010012003c2fe8237000a0d3c3a6800d0006018415980118492025a007c003032e001400f800700021c6c006805b0ba206fc0a9814f096e043c0f981cb001618ac2b581c30dee220477288b711721f0440e818b05d6493a005c00d1ad2000a004c00d00064eb445987fb116a458c003871b0002093c0df805b032e002408982bb0e1e213c91e837f024500261cd832f07fe3bb42f7821d065900160ab8001800e0024000800b001e000c002855d001a21a40018007000a1574005821d000200340088a93173622243f483ba80231e045e38c850575002e00280090e02001c38d800d0016004c6a181c1033a007c0fd81f70e9612fc22d8a0d07d608b406580108027)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35021 : (runProg 6 (evenMask 217) (s35021,get4 s35021 0) p35021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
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
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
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
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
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
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h30 h31 h32 h42 h47 h56 h64 h77 h78 h86 h96 h106 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35021 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3581,(R Z7533 u31 31),(R u1 Z4 1)⟩,⟨Z969,Z4651,Z969,Z969⟩,⟨(R u117 Z1909 117),(R Z5538 u56 56),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2659,(R Z6578 u31 31),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z207 65),Z3800,(R (R Z7766 u30 30) u47 47),(R u65 Z207 65)⟩,⟨(R u32 Z1187 32),(R Z5091 u86 86),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2041,Z5730,Z2041,Z2041⟩,⟨(R u53 Z2819 53),Z6864,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4212,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1374,(R Z5254 u56 56),Z1374,Z1374⟩,⟨Z2226,(R Z5865 u56 56),Z2226,Z2226⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7072 u30 30),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u78 Z696 78),Z4418,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1692 65),Z5398,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2439,Z6306,Z2439,Z2439⟩,⟨(R u128 Z3298 128),(R Z7290 u47 47),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,(R Z7647 u30 30),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),Z4676,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1951,(R Z5568 u56 56),Z1951,Z1951⟩,⟨(R u124 Z2703 124),(R Z6642 u47 47),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z281,Z3874,(R Z7805 u47 47),Z281⟩,⟨(R u57 Z1250 57),(R Z5136 u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2070,Z5789,Z2070,Z2070⟩,⟨(R u128 Z2893 128),Z6934,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R Z545 u79 79),Z4257,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 Z1400 32),Z5291,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u42 Z2255 42),Z6006,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u121 Z3037 121),(R Z7129 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4506,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1764 u106 106),(R Z5427 u56 56),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6366 u31 31),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3359,Z7429,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3713,(R Z7693 u30 30),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1079,Z4706,Z1079,Z1079⟩,⟨Z1974,Z5672,Z1974,Z1974⟩,⟨(R u117 Z2737 117),Z6719,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4126 u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1311 u30 30),(R Z5170 u86 86),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u121 Z2123 121),(R Z5813 u56 56),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2918 57),(R Z6983 u31 31),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4325,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1473 u13 13) u31 31),Z5325,(R (R Z1473 u13 13) u31 31),(R (R Z1473 u13 13) u31 31)⟩,⟨(R u77 Z2330 77),Z6082,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7190,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z885,(R Z4538 u56 56),Z885,Z885⟩,⟨Z1816,Z5480,Z1816,Z1816⟩,⟨(R u128 Z2497 128),Z6450,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3465,(R Z7449 u30 30),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3758,(R (R Z7736 u30 30) u31 31),(R u68 Z163 68)⟩,⟨Z1163,(R Z5062 u86 86),Z1163,Z1163⟩,⟨Z2014,(R Z5694 u56 56),Z2014,Z2014⟩,⟨(R u53 Z2758 53),Z6788,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4169 u86 86),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1338,Z5200,Z1338,Z1338⟩,⟨(R u42 Z2161 42),(R Z5839 u56 56),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u121 Z2939 121),(R Z7019 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 (R u77 Z680 77) 78),Z4368,(R u78 (R u77 Z680 77) 78),(R u78 (R u77 Z680 77) 78)⟩,⟨Z1594,Z5365,Z1594,Z1594⟩,⟨(R u42 Z2365 42),Z6162,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u128 Z3199 128),(R (R Z7248 u30 30) u31 31),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z938,Z4616,Z938,Z938⟩,⟨(R u68 Z1854 68),(R Z5499 u56 56),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2585,(R Z6521 u47 47),Z2585,Z2585⟩,⟨Z3536,(R Z7471 u47 47),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3591,(R Z7569 u31 31),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R Z4657 u56 56),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1917 117),Z5552,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2663,(R (R Z6590 u31 31) u47 47),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z214 65),Z3823,(R (R Z7779 u31 31) u47 47),(R u65 Z214 65)⟩,⟨Z1215,(R Z5097 u86 86),Z1215,Z1215⟩,⟨(R Z2055 u56 56),(R Z5734 u56 56),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u117 Z2833 117),Z6874,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z493,Z4230,Z493,Z493⟩,⟨Z1379,(R Z5264 u56 56),Z1379,Z1379⟩,⟨Z2233,Z5935,Z2233,Z2233⟩,⟨Z2999,Z7076,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z710 15),Z4480,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u65 Z1703 65),Z5406,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2449 u79 79),Z6318,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨(R u128 (R Z3314 u96 96) 128),Z7404,(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R Z7655 u31 31),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),Z4688,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1959,Z5575,Z1959,Z1959⟩,⟨(R u53 Z2721 53),Z6658,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3878,Z7823,(R u15 Z301 15)⟩,⟨(R u121 Z1270 121),(R Z5142 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2076,Z5794,Z2076,Z2076⟩,⟨Z2897,Z6940,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z554 4),Z4292,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1423,Z5297,Z1423,Z1423⟩,⟨(R u124 Z2278 124),Z6022,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 Z3041 121),(R (R Z7134 u30 30) u47 47),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4510,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,Z5452,Z1787,Z1787⟩,⟨Z2482,Z6382,Z2482,Z2482⟩,⟨Z3380,(R Z7434 u30 30),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3721,(R Z7701 u31 31),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1098 u30 30),(R Z4716 u56 56),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1984,Z5679,Z1984,Z1984⟩,⟨(R u117 Z2741 117),Z6733,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4142 u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1316,(R (R Z5174 u56 56) u86 86),Z1316,Z1316⟩,⟨(R Z2131 u106 106),Z5821,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2927 57),(R (R Z6998 u30 30) u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4334,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u77 Z1481 77),(R Z5336 u56 56),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u77 Z2339 77),Z6110,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7195,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z892,Z4550,Z892,Z892⟩,⟨(R u4 Z1825 4),(R Z5484 u56 56),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2502,Z6466,Z2502,Z2502⟩,⟨Z3491,(R Z7454 u31 31),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3762,(R Z7743 u30 30),(R u68 Z167 68)⟩,⟨Z1169,(R Z5071 u86 86),Z1169,Z1169⟩,⟨Z2022,(R Z5703 u56 56),Z2022,Z2022⟩,⟨(R u53 Z2762 53),Z6821,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4176 u56 56) u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1343,(R Z5218 u56 56),Z1343,Z1343⟩,⟨(R Z2210 u47 47),Z5845,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2943 121),Z7027,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 (R u77 Z684 77) 78),Z4390,(R u78 (R u77 Z684 77) 78),(R u78 (R u77 Z684 77) 78)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5369 u56 56),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u78 Z2383 78),(R Z6194 u30 30),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7261 u31 31),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z944,Z4629,Z944,Z944⟩,⟨(R u68 Z1862 68),(R Z5505 u56 56),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2608,(R (R Z6536 u30 30) u31 31),Z2608,Z2608⟩,⟨Z3543,(R Z7480 u47 47),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R Z7601 u31 31),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),Z4666,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1935,Z5557,Z1935,Z1935⟩,⟨Z2670,Z6606,Z2670,Z2670⟩⟩,⟨⟨Z244,Z3837,(R Z7785 u31 31),Z244⟩,⟨(R Z1231 u86 86),(R Z5106 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2060,(R Z5739 u56 56),Z2060,Z2060⟩,⟨(R u117 Z2843 117),Z6895,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4239 u56 56),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1389,(R Z5281 u56 56),Z1389,Z1389⟩,⟨Z2237,Z5970,Z2237,Z2237⟩,⟨(R u57 Z3013 57),Z7084,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R (R u15 (R Z731 u13 13) 15) u31 31) u47 47),Z4491,(R (R (R u15 (R Z731 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z731 u13 13) 15) u31 31) u47 47)⟩,⟨(R u42 Z1729 42),Z5411,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R Z2453 u79 79),Z6334,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3337,Z7409,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3682,Z7663,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),Z4692,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1965,Z5580,Z1965,Z1965⟩,⟨(R u53 Z2725 53),Z6674,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3882,(R Z7830 u47 47),(R Z328 u79 79)⟩,⟨(R u121 Z1277 121),(R Z5159 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2080,Z5800,Z2080,Z2080⟩,⟨Z2901,(R Z6950 u31 31),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z561 4),(R Z4300 u56 56),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u124 Z1435 124),(R Z5303 u56 56),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2318 u13 13) u47 47),Z6050,(R (R Z2318 u13 13) u47 47),(R (R Z2318 u13 13) u47 47)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7140 u31 31),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u65 Z854 65),Z4520,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1797,Z5457,Z1797,Z1797⟩,⟨(R u128 Z2488 128),Z6406,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3415,Z7440,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3732,(R Z7715 u47 47),(R u4 Z152 4)⟩,⟨Z1135,(R Z4720 u56 56),Z1135,Z1135⟩,⟨Z2004,(R Z5683 u56 56),Z2004,Z2004⟩,⟨(R u117 Z2745 117),Z6758,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4154 u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1325,(R (R Z5179 u56 56) u86 86),Z1325,Z1325⟩,⟨(R u42 Z2147 42),Z5826,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u121 Z2931 121),(R Z7005 u31 31),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 (R u77 Z632 77) 78),Z4346,(R u78 (R u77 Z632 77) 78),(R u78 (R u77 Z632 77) 78)⟩,⟨Z1495,Z5355,Z1495,Z1495⟩,⟨Z2350,Z6126,Z2350,Z2350⟩,⟨(R Z3179 u64 64),(R Z7206 u31 31),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z913 u86 86),Z4598,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1833 4),Z5489,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6486,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3500,(R (R Z7458 u31 31) u47 47),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3780,(R (R Z7751 u30 30) u47 47),(R u68 Z171 68)⟩,⟨Z1176,(R Z5076 u86 86),Z1176,Z1176⟩,⟨Z2026,Z5719,Z2026,Z2026⟩,⟨(R u117 Z2782 117),Z6833,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4186 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1364 u31 31),Z5226,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2217,Z5852,Z2217,Z2217⟩,⟨(R u57 Z2951 57),(R Z7034 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 (R u77 Z688 77) 78),(R Z4405 u56 56),(R u78 (R u77 Z688 77) 78),(R u78 (R u77 Z688 77) 78)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z5389,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨(R u78 Z2394 78),Z6214,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R (R Z3237 u31 31) u47 47),Z7268,(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨Z954,(R Z4634 u56 56),Z954,Z954⟩,⟨(R u53 Z1879 53),Z5525,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2613,(R Z6550 u30 30),Z2613,Z2613⟩,⟨Z3566,(R Z7502 u30 30),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R Z7627 u47 47),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),Z4671,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1942,(R Z5562 u56 56),Z1942,Z1942⟩,⟨(R u124 Z2694 124),Z6622,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R Z254 u14 14),Z3861,(R Z7792 u31 31),(R Z254 u14 14)⟩,⟨Z1235,(R Z5113 u86 86),Z1235,Z1235⟩,⟨Z2065,Z5745,Z2065,Z2065⟩,⟨(R u117 Z2847 117),(R Z6908 u31 31),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z540 u79 79),Z4250,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1393,Z5286,Z1393,Z1393⟩,⟨Z2241,(R Z5990 u30 30),Z2241,Z2241⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7123,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u32 Z777 32),(R Z4498 u56 56),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1760 u106 106),Z5420,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2469,Z6350,Z2469,Z2469⟩,⟨Z3352,Z7423,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3696,(R Z7682 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1065 117),Z4701,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1970,Z5656,Z1970,Z1970⟩,⟨(R u53 Z2731 53),(R Z6690 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z333 u79 79),Z3886,(R Z7840 u47 47),(R Z333 u79 79)⟩,⟨Z1288,(R Z5164 u86 86),Z1288,Z1288⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5806,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u128 Z2905 128),Z6967,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4314,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1469 u30 30) u31 31),Z5312,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2322,Z6070,Z2322,Z2322⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z7155 u47 47),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z875,Z4530,Z875,Z875⟩,⟨Z1808,Z5473,Z1808,Z1808⟩,⟨(R u128 Z2492 128),Z6422,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3428,(R Z7445 u30 30),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3738,Z7728,(R u4 Z158 4)⟩,⟨Z1157,Z4732,Z1157,Z1157⟩,⟨Z2010,Z5688,Z2010,Z2010⟩,⟨(R u117 Z2750 117),(R Z6783 u30 30),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4162 u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1330,(R Z5185 u86 86),Z1330,Z1330⟩,⟨(R u42 Z2154 42),(R Z5833 u56 56),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u121 Z2935 121),Z7012,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u77 Z644 77),(R Z4356 u56 56),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u78 Z1545 78),(R Z5359 u56 56),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2356,Z6146,Z2356,Z2356⟩,⟨(R Z3183 u30 30),(R Z7229 u31 31),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z917,(R Z4606 u56 56),Z917,Z917⟩,⟨(R u4 Z1838 4),Z5494,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2560,Z6506,Z2560,Z2560⟩,⟨Z3530,Z7463,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z175,Z3793,(R Z7759 u30 30),Z175⟩,⟨Z1180,(R Z5086 u86 86),Z1180,Z1180⟩,⟨Z2030,Z5725,Z2030,Z2030⟩,⟨(R Z2805 u86 86),(R Z6850 u31 31),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u65 Z428 65),Z4198,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1369,Z5233,Z1369,Z1369⟩,⟨Z2222,(R Z5858 u56 56),Z2222,Z2222⟩,⟨(R u57 Z2955 57),Z7047,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4413,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5393 u56 56),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2430,Z6226,Z2430,Z2430⟩,⟨Z3263,Z7279,Z3263,Z3263⟩⟩,⟨⟨Z964,Z4644,Z964,Z964⟩,⟨(R u117 Z1900 117),Z5531,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2639,(R (R Z6558 u30 30) u47 47),Z2639,Z2639⟩,⟨Z3574,(R (R Z7522 u30 30) u31 31),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3585,(R Z7534 u31 31),(R u1 Z8 1)⟩,⟨Z970,Z4652,Z970,Z970⟩,⟨(R u117 Z1911 117),Z5540,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2660,(R Z6582 u31 31),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z208 65),Z3801,(R Z7771 u31 31),(R u65 Z208 65)⟩,⟨(R u32 Z1193 32),(R Z5093 u86 86),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2045,Z5731,Z2045,Z2045⟩,⟨(R u53 Z2820 53),Z6869,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z472 78),Z4222,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1375,Z5256,Z1375,Z1375⟩,⟨Z2228,Z5868,Z2228,Z2228⟩,⟨(R u121 Z2977 121),(R Z7073 u31 31),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z697 78),Z4419,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u65 Z1694 65),(R Z5399 u56 56),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2441,(R Z6310 u30 30),Z2441,Z2441⟩,⟨(R u128 (R u124 Z3301 124) 128),Z7399,(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,(R Z7648 u30 30),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),(R Z4678 u56 56),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1954,Z5570,Z1954,Z1954⟩,⟨(R u124 Z2709 124),(R Z6644 u47 47),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u15 Z290 15),Z3875,(R Z7812 u47 47),(R u15 Z290 15)⟩,⟨(R u57 Z1254 57),(R Z5137 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2071,Z5790,Z2071,Z2071⟩,⟨(R u128 Z2894 128),(R Z6936 u30 30),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z546,Z4259,Z546,Z546⟩,⟨(R u32 Z1405 32),Z5293,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2267 u60 60),Z6010,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 Z3038 121),(R Z7131 u30 30),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4507,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z5429,Z1765,Z1765⟩,⟨(R (R Z2478 u47 47) u64 64),Z6370,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3373,Z7430,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3716,(R (R Z7694 u30 30) u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1082,Z4707,Z1082,Z1082⟩,⟨Z1975,Z5673,Z1975,Z1975⟩,⟨(R u117 Z2738 117),Z6723,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4128 u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1313 u30 30),(R Z5171 u86 86),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u121 Z2125 121),Z5816,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2920 57),(R Z6989 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4326,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u77 Z1476 77),Z5326,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2332,(R Z6090 u47 47),Z2332,Z2332⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7191,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z887,(R Z4540 u56 56),Z887,Z887⟩,⟨Z1817,Z5481,Z1817,Z1817⟩,⟨Z2498,(R Z6454 u30 30),Z2498,Z2498⟩,⟨Z3467,(R (R Z7450 u30 30) u47 47),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3759,(R (R Z7737 u30 30) u31 31),(R u68 Z164 68)⟩,⟨Z1164,(R Z5065 u86 86),Z1164,Z1164⟩,⟨Z2016,Z5697,Z2016,Z2016⟩,⟨(R u53 Z2759 53),Z6789,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4170 u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1339,(R Z5204 u56 56),Z1339,Z1339⟩,⟨(R u42 Z2162 42),Z5841,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u121 Z2940 121),Z7022,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 (R u77 Z681 77) 78),Z4376,(R u78 (R u77 Z681 77) 78),(R u78 (R u77 Z681 77) 78)⟩,⟨Z1597,Z5366,Z1597,Z1597⟩,⟨Z2376,Z6174,Z2376,Z2376⟩,⟨(R u128 Z3200 128),(R Z7253 u30 30),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z940,Z4619,Z940,Z940⟩,⟨(R u68 Z1857 68),Z5501,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2602,(R Z6522 u47 47),Z2602,Z2602⟩,⟨Z3538,Z7475,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3593,(R (R Z7588 u30 30) u31 31),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),(R Z4658 u56 56),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1919,Z5553,Z1919,Z1919⟩,⟨Z2665,(R (R Z6592 u31 31) u47 47),Z2665,Z2665⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3830,(R Z7782 u31 31),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1218,(R (R Z5098 u56 56) u86 86),Z1218,Z1218⟩,⟨(R Z2056 u56 56),Z5736,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u117 Z2834 117),(R Z6878 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u15 Z500 15),Z4234,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1384,Z5266,Z1384,Z1384⟩,⟨Z2234,Z5954,Z2234,Z2234⟩,⟨(R u57 Z3010 57),Z7077,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R (R u15 (R Z728 u13 13) 15) u31 31) u47 47),Z4484,(R (R (R u15 (R Z728 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z728 u13 13) 15) u31 31) u47 47)⟩,⟨Z1706,Z5407,Z1706,Z1706⟩,⟨(R Z2450 u79 79),Z6322,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3317,Z7405,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3675,(R Z7656 u31 31),(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),Z4689,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1961,Z5576,Z1961,Z1961⟩,⟨(R u53 Z2722 53),(R Z6662 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z304,Z3879,(R Z7824 u47 47),Z304⟩,⟨(R u121 Z1271 121),(R (R Z5144 u56 56) u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2077,Z5795,Z2077,Z2077⟩,⟨Z2898,Z6941,Z2898,Z2898⟩⟩,⟨⟨(R u4 Z555 4),Z4293,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u124 Z1424 124),(R Z5299 u56 56),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2290 u106 106),Z6034,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7137 u31 31),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4511,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z5453,Z1788,Z1788⟩,⟨(R u128 Z2483 128),Z6386,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3382,(R Z7435 u31 31),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3722,(R (R Z7702 u31 31) u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1100 u30 30),(R Z4717 u56 56),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1998 u47 47),Z5680,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2742 117),Z6734,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4143 u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1317,(R Z5176 u86 86),Z1317,Z1317⟩,⟨(R u42 Z2138 42),Z5822,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z2928 57),(R Z7002 u31 31),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4338,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u77 Z1485 77),Z5338,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2342,Z6114,Z2342,Z2342⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7196,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z899,Z4552,Z899,Z899⟩,⟨(R u4 Z1827 4),Z5486,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6470,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3493,(R Z7455 u31 31),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3763,(R Z7744 u30 30),(R u68 Z168 68)⟩,⟨Z1172,(R Z5072 u86 86),Z1172,Z1172⟩,⟨Z2023,(R Z5704 u56 56),Z2023,Z2023⟩,⟨(R u53 Z2763 53),Z6823,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4182 u86 86),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1344,Z5220,Z1344,Z1344⟩,⟨(R Z2212 u47 47),Z5846,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2944 121),(R Z7028 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 (R u77 Z685 77) 78),Z4392,(R u78 (R u77 Z685 77) 78),(R u78 (R u77 Z685 77) 78)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5371,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u78 Z2384 78),Z6202,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7262 u31 31) u47 47),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z945,Z4630,Z945,Z945⟩,⟨(R u68 Z1863 68),Z5508,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2609,(R Z6538 u30 30),Z2609,Z2609⟩,⟨Z3547,(R Z7483 u47 47),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R (R Z7602 u31 31) u47 47),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),Z4668,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1937,Z5558,Z1937,Z1937⟩,⟨(R (R Z2691 u56 56) u60 60),Z6610,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨(R Z249 u14 14),Z3840,(R Z7787 u31 31),(R Z249 u14 14)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5107 u86 86),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2061,Z5741,Z2061,Z2061⟩,⟨(R u117 Z2844 117),(R Z6898 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z517,(R Z4240 u56 56),Z517,Z517⟩,⟨Z1390,Z5283,Z1390,Z1390⟩,⟨Z2238,Z5974,Z2238,Z2238⟩,⟨(R u57 Z3014 57),Z7093,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z758,Z4493,Z758,Z758⟩,⟨Z1735,(R Z5413 u56 56),Z1735,Z1735⟩,⟨Z2454,(R Z6338 u47 47),Z2454,Z2454⟩,⟨Z3339,(R Z7414 u31 31),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3684,Z7673,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4693 u56 56),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1966,(R Z5582 u56 56),Z1966,Z1966⟩,⟨(R u53 Z2726 53),(R Z6678 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3883,(R Z7834 u47 47),(R Z329 u79 79)⟩,⟨(R u121 Z1279 121),(R Z5160 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2081,Z5801,Z2081,Z2081⟩,⟨(R u128 Z2902 128),Z6955,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4306,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u124 Z1436 124),Z5305,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2319 u13 13) u47 47),Z6054,(R (R Z2319 u13 13) u47 47),(R (R Z2319 u13 13) u47 47)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7141 u31 31),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z859,Z4522,Z859,Z859⟩,⟨Z1802,(R Z5460 u56 56),Z1802,Z1802⟩,⟨Z2489,(R Z6410 u30 30),Z2489,Z2489⟩,⟨Z3417,(R Z7441 u47 47),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3733,Z7719,(R u4 Z154 4)⟩,⟨(R Z1151 u31 31),Z4729,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2005,Z5685,Z2005,Z2005⟩,⟨(R u117 Z2747 117),Z6760,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4157 u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1326,(R Z5181 u86 86),Z1326,Z1326⟩,⟨(R u42 Z2149 42),Z5827,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u121 Z2932 121),(R (R Z7006 u31 31) u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 (R u77 Z633 77) 78),Z4350,(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,⟨(R u78 Z1532 78),Z5356,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2351,(R Z6130 u30 30),Z2351,Z2351⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7212 u47 47),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z914,Z4600,Z914,Z914⟩,⟨(R u4 Z1834 4),(R Z5490 u56 56),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6494 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3505,(R Z7459 u31 31),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3782,(R Z7754 u30 30),(R u68 Z172 68)⟩,⟨Z1177,(R Z5079 u86 86),Z1177,Z1177⟩,⟨Z2027,(R Z5721 u56 56),Z2027,Z2027⟩,⟨(R u117 Z2784 117),Z6835,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4188 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1366 u31 31),Z5227,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2219,(R Z5853 u56 56),Z2219,Z2219⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7038,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4406 u56 56),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z5390,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨(R Z2395 u106 106),Z6218,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u128 Z3243 128),(R Z7269 u47 47),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z956,(R Z4635 u56 56),Z956,Z956⟩,⟨(R u53 Z1885 53),Z5527,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2623,(R Z6554 u30 30),Z2623,Z2623⟩,⟨Z3568,Z7504,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R (R Z7643 u30 30) u31 31),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),Z4672,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1943,Z5564,Z1943,Z1943⟩,⟨(R u124 Z2697 124),Z6630,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u78 Z263 78),Z3866,Z7799,(R u78 Z263 78)⟩,⟨(R u57 Z1239 57),(R Z5114 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2066,(R Z5748 u56 56),Z2066,Z2066⟩,⟨(R u117 Z2848 117),Z6910,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z541 u79 79),Z4252,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1394,Z5287,Z1394,Z1394⟩,⟨Z2242,(R Z5994 u31 31),Z2242,Z2242⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7124,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u32 Z778 32),(R Z4499 u56 56),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1761,Z5423,Z1761,Z1761⟩,⟨Z2472,Z6354,Z2472,Z2472⟩,⟨Z3353,(R Z7424 u30 30),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3707,(R (R Z7688 u30 30) u31 31),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),Z4702,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1971,(R Z5659 u56 56),Z1971,Z1971⟩,⟨(R u53 Z2732 53),(R Z6692 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z334,Z3930,(R Z7843 u47 47),Z334⟩,⟨Z1291,(R Z5165 u86 86),Z1291,Z1291⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z5807 u56 56),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2908,(R Z6968 u47 47),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z577 68),Z4316,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1470 u13 13) u30 30) u31 31),Z5319,(R (R (R Z1470 u13 13) u30 30) u31 31),(R (R (R Z1470 u13 13) u30 30) u31 31)⟩,⟨(R u77 Z2325 77),Z6074,(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R Z7160 u47 47),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z877,Z4532,Z877,Z877⟩,⟨Z1813,Z5476,Z1813,Z1813⟩,⟨Z2493,Z6426,Z2493,Z2493⟩,⟨Z3430,(R Z7446 u30 30),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3739,(R (R Z7733 u30 30) u31 31),(R u68 Z160 68)⟩,⟨Z1158,(R Z5057 u86 86),Z1158,Z1158⟩,⟨Z2011,(R Z5689 u56 56),Z2011,Z2011⟩,⟨(R u117 Z2751 117),(R Z6784 u31 31),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4164 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1335,(R (R Z5188 u56 56) u86 86),Z1335,Z1335⟩,⟨(R u42 Z2156 42),(R Z5834 u56 56),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u121 Z2936 121),(R Z7013 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u77 Z645 77),Z4362,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5361,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u42 Z2359 42),Z6150,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7235 u47 47),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z924,(R Z4607 u56 56),Z924,Z924⟩,⟨(R u68 Z1848 68),(R Z5495 u56 56),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2576,Z6510,Z2576,Z2576⟩,⟨Z3531,Z7464,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3794,(R (R Z7760 u30 30) u47 47),(R u1 Z176 1)⟩,⟨Z1181,(R Z5087 u86 86),Z1181,Z1181⟩,⟨Z2032,Z5726,Z2032,Z2032⟩,⟨Z2806,(R Z6852 u31 31),Z2806,Z2806⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4200,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1370,Z5234,Z1370,Z1370⟩,⟨Z2223,(R Z5859 u56 56),Z2223,Z2223⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7050 u47 47),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4414,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1659,Z5395,Z1659,Z1659⟩,⟨Z2432,Z6294,Z2432,Z2432⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7280 u47 47),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z966,Z4646,Z966,Z966⟩,⟨(R u117 Z1903 117),Z5533,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2645,(R (R Z6560 u30 30) u47 47),Z2645,Z2645⟩,⟨Z3575,(R Z7525 u30 30),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3586,(R Z7535 u31 31),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),Z4653,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1913 117),Z5541,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2661,(R Z6586 u31 31),Z2661,Z2661⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3803,(R Z7772 u31 31),(R u77 (R u65 Z212 65) 77)⟩,⟨(R u32 Z1196 32),(R Z5094 u86 86),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2052,Z5732,Z2052,Z2052⟩,⟨(R u53 Z2821 53),Z6870,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z478 78),Z4224,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1377,Z5261,Z1377,Z1377⟩,⟨Z2230,(R Z5871 u56 56),Z2230,Z2230⟩,⟨(R u121 Z2979 121),Z7074,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4420,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u65 Z1698 65),Z5401,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2444,(R Z6314 u31 31),Z2444,Z2444⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7401 u30 30),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R (R Z7649 u30 30) u47 47),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),(R Z4680 u56 56),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1955,Z5571,Z1955,Z1955⟩,⟨(R u124 Z2710 124),Z6646,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u15 Z295 15),Z3876,Z7818,(R u15 Z295 15)⟩,⟨(R u121 Z1265 121),(R Z5139 u86 86),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2072,Z5791,Z2072,Z2072⟩,⟨Z2895,(R Z6937 u31 31),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z548 4),Z4288,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1406 32),(R Z5294 u56 56),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u124 Z2274 124),Z6014,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 Z3039 121),(R Z7132 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4508,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1779,Z5446,Z1779,Z1779⟩,⟨(R (R Z2479 u47 47) u64 64),Z6374,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3375,(R Z7431 u47 47),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3718,(R Z7699 u31 31),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,Z4708,Z1088,Z1088⟩,⟨Z1976,(R Z5676 u56 56),Z1976,Z1976⟩,⟨(R u117 Z2739 117),Z6725,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4130 u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1314 u30 30),(R Z5172 u86 86),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u121 Z2126 121),Z5818,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2921 57),(R (R Z6992 u30 30) u31 31),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4327,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1478,Z5332,Z1478,Z1478⟩,⟨(R u77 Z2334 77),(R Z6092 u47 47),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7192 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z888,Z4546,Z888,Z888⟩,⟨Z1818,Z5482,Z1818,Z1818⟩,⟨(R u128 Z2499 128),(R Z6458 u31 31),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3488,(R Z7451 u30 30),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3760,(R (R (R Z7738 u30 30) u31 31) u47 47),(R u68 Z165 68)⟩,⟨Z1165,(R Z5066 u86 86),Z1165,Z1165⟩,⟨Z2018,(R Z5698 u56 56),Z2018,Z2018⟩,⟨(R u53 Z2760 53),(R Z6790 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z384,(R (R Z4174 u56 56) u86 86),Z384,Z384⟩,⟨Z1340,Z5206,Z1340,Z1340⟩,⟨Z2189,Z5842,Z2189,Z2189⟩,⟨(R u121 Z2941 121),Z7023,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 (R u77 Z682 77) 78),Z4380,(R u78 (R u77 Z682 77) 78),(R u78 (R u77 Z682 77) 78)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5367,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u78 Z2378 78),Z6178,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3209,(R (R Z7254 u30 30) u47 47),Z3209,Z3209⟩⟩,⟨⟨Z941,Z4620,Z941,Z941⟩,⟨(R u68 Z1859 68),Z5502,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2605,Z6526,Z2605,Z2605⟩,⟨Z3540,(R Z7476 u47 47),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,(R Z7593 u30 30),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),(R Z4659 u56 56),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1924,Z5554,Z1924,Z1924⟩,⟨Z2666,(R Z6594 u31 31),Z2666,Z2666⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3833,(R Z7783 u31 31),(R u77 (R u65 Z219 65) 77)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5100 u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2058,Z5737,Z2058,Z2058⟩,⟨(R u117 Z2835 117),Z6886,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u15 Z505 15),(R Z4237 u56 56),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1386,Z5277,Z1386,Z1386⟩,⟨Z2235,Z5958,Z2235,Z2235⟩,⟨(R u57 Z3011 57),Z7078,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R (R u15 (R Z729 u13 13) 15) u31 31) u47 47),Z4488,(R (R (R u15 (R Z729 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z729 u13 13) 15) u31 31) u47 47)⟩,⟨Z1712,(R Z5408 u56 56),Z1712,Z1712⟩,⟨(R Z2451 u79 79),Z6326,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3331,Z7407,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,(R (R Z7657 u31 31) u47 47),(R u65 Z34 65)⟩,⟨Z1023,Z4690,Z1023,Z1023⟩,⟨Z1962,(R Z5577 u56 56),Z1962,Z1962⟩,⟨(R u53 Z2723 53),(R Z6664 u47 47),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z317,Z3880,Z7825,Z317⟩,⟨(R u121 Z1274 121),(R Z5146 u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2078,Z5797,Z2078,Z2078⟩,⟨(R u128 Z2899 128),Z6942,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4294,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u124 Z1429 124),Z5301,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2295,Z6042,Z2295,Z2295⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z7138 u31 31),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4512,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,Z5455,Z1789,Z1789⟩,⟨Z2485,Z6394,Z2485,Z2485⟩,⟨Z3412,Z7438,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3724,Z7706,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1101 u30 30),(R Z4718 u56 56),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2001 u47 47),Z5681,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2743 117),Z6742,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4146 u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1319,(R Z5177 u86 86),Z1319,Z1319⟩,⟨(R u42 Z2143 42),Z5823,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u57 Z2929 57),(R Z7003 u31 31),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z595,Z4340,Z595,Z595⟩,⟨(R u77 Z1487 77),Z5339,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2348,Z6118,Z2348,Z2348⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7198,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z905,Z4592,Z905,Z905⟩,⟨(R u4 Z1828 4),Z5487,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6478,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3495,(R Z7456 u31 31),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3775,(R (R Z7745 u30 30) u47 47),(R u68 Z169 68)⟩,⟨Z1174,(R Z5073 u86 86),Z1174,Z1174⟩,⟨Z2024,Z5707,Z2024,Z2024⟩,⟨(R u117 Z2780 117),Z6825,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4183 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1349,Z5223,Z1349,Z1349⟩,⟨(R Z2215 u47 47),(R Z5848 u56 56),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2945 121),(R Z7031 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 (R u77 Z686 77) 78),Z4396,(R u78 (R u77 Z686 77) 78),(R u78 (R u77 Z686 77) 78)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5386 u56 56),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u78 Z2389 78),Z6206,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z7263 u31 31),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z948,Z4632,Z948,Z948⟩,⟨Z1871,Z5521,Z1871,Z1871⟩,⟨Z2610,(R Z6542 u30 30),Z2610,Z2610⟩,⟨Z3550,Z7484,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R Z7615 u47 47),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),Z4669,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1939,Z5559,Z1939,Z1939⟩,⟨(R (R Z2692 u56 56) u60 60),Z6614,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨(R Z250 u14 14),Z3841,(R (R Z7788 u31 31) u47 47),(R Z250 u14 14)⟩,⟨(R Z1233 u96 96),(R Z5108 u86 86),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2062,Z5742,Z2062,Z2062⟩,⟨(R u117 Z2845 117),Z6902,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z529,Z4246,Z529,Z529⟩,⟨Z1391,Z5284,Z1391,Z1391⟩,⟨Z2239,Z5982,Z2239,Z2239⟩,⟨(R u57 Z3015 57),(R Z7109 u31 31),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4494,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1744,(R Z5414 u56 56),Z1744,Z1744⟩,⟨Z2465,(R Z6340 u47 47),Z2465,Z2465⟩,⟨Z3341,Z7419,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3686,Z7674,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4694 u56 56),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1968,(R Z5583 u56 56),Z1968,Z1968⟩,⟨(R u53 Z2728 53),(R Z6680 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z330,Z3884,Z7835,Z330⟩,⟨(R u121 Z1280 121),(R (R Z5161 u56 56) u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2082,(R Z5803 u56 56),Z2082,Z2082⟩,⟨(R u128 Z2903 128),(R Z6956 u47 47),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4308,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1441 u96 96),(R Z5308 u56 56),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2320 u13 13),Z6058,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R (R Z7142 u31 31) u47 47),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z864,Z4524,Z864,Z864⟩,⟨Z1803,Z5462,Z1803,Z1803⟩,⟨(R u128 Z2490 128),(R Z6414 u31 31),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3422,Z7442,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3735,(R Z7720 u47 47),(R u4 Z156 4)⟩,⟨(R Z1153 u31 31),Z4730,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2007,Z5686,Z2007,Z2007⟩,⟨(R u117 Z2748 117),(R Z6761 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4158 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1328,(R Z5182 u86 86),Z1328,Z1328⟩,⟨(R u42 Z2150 42),(R Z5828 u56 56),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u121 Z2933 121),(R Z7007 u31 31),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 (R u77 Z634 77) 78),Z4352,(R u78 (R u77 Z634 77) 78),(R u78 (R u77 Z634 77) 78)⟩,⟨Z1533,Z5357,Z1533,Z1533⟩,⟨(R u42 Z2353 42),(R Z6134 u31 31),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7215,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z915 u86 86),Z4604,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1836 4),Z5492,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6498 u31 31),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3506,Z7461,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3787,(R Z7755 u30 30),(R u68 Z173 68)⟩,⟨Z1178,(R Z5081 u86 86),Z1178,Z1178⟩,⟨Z2028,Z5723,Z2028,Z2028⟩,⟨(R u117 Z2785 117),(R (R Z6839 u30 30) u31 31),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4190,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R Z1367 u31 31),Z5228,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2220,Z5855,Z2220,Z2220⟩,⟨(R u57 Z2953 57),Z7042,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4407 u56 56),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z5391,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2428,(R Z6222 u47 47),Z2428,Z2428⟩,⟨(R u128 Z3245 128),Z7274,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z958,(R Z4636 u56 56),Z958,Z958⟩,⟨(R u53 Z1888 53),(R Z5528 u56 56),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2634,(R Z6556 u30 30),Z2634,Z2634⟩,⟨Z3569,Z7514,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R Z7645 u30 30),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),Z4673,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1945,Z5565,Z1945,Z1945⟩,⟨Z2699,Z6634,Z2699,Z2699⟩⟩,⟨⟨(R u78 Z269 78),Z3868,(R Z7800 u47 47),(R u78 Z269 78)⟩,⟨(R u57 Z1242 57),(R Z5131 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2067,(R Z5749 u56 56),Z2067,Z2067⟩,⟨(R u128 Z2890 128),Z6913,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z543,Z4254,Z543,Z543⟩,⟨(R u32 Z1395 32),(R Z5288 u56 56),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u42 Z2243 42),Z5998,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7126,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4500 u56 56),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1762 u106 106),Z5424,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6358,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3355,(R Z7425 u31 31),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3710,(R Z7691 u30 30),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),Z4704,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1972,Z5661,Z1972,Z1972⟩,⟨(R u53 Z2735 53),Z6694,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3954,(R Z7846 u47 47),(R u4 Z335 4)⟩,⟨Z1302,(R Z5167 u86 86),Z1302,Z1302⟩,⟨(R u57 Z2095 57),Z5809,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2914 57),(R Z6972 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4322,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1471 u13 13) u30 30) u31 31),Z5320,(R (R (R Z1471 u13 13) u30 30) u31 31),(R (R (R Z1471 u13 13) u30 30) u31 31)⟩,⟨Z2326,Z6077,Z2326,Z2326⟩,⟨(R u124 Z3102 124),(R Z7167 u47 47),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z879,Z4533,Z879,Z879⟩,⟨Z1814,(R Z5477 u56 56),Z1814,Z1814⟩,⟨(R u128 Z2494 128),Z6430,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3460,(R Z7447 u30 30),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3741,(R (R Z7734 u30 30) u31 31),(R u68 Z161 68)⟩,⟨Z1160,(R Z5059 u86 86),Z1160,Z1160⟩,⟨Z2012,Z5691,Z2012,Z2012⟩,⟨(R u117 Z2752 117),Z6785,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4166 u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1336,(R (R Z5189 u56 56) u86 86),Z1336,Z1336⟩,⟨(R u42 Z2157 42),Z5837,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u121 Z2937 121),Z7016,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R u77 Z651 77) u79 79),Z4364,(R (R u77 Z651 77) u79 79),(R (R u77 Z651 77) u79 79)⟩,⟨Z1590,Z5362,Z1590,Z1590⟩,⟨(R u42 Z2360 42),Z6154,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u128 Z3195 128),(R Z7239 u31 31),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z930,(R Z4608 u56 56),Z930,Z930⟩,⟨(R u68 Z1851 68),Z5497,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2581,Z6514,Z2581,Z2581⟩,⟨Z3533,(R Z7465 u47 47),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3795,(R (R Z7763 u30 30) u47 47),(R u65 Z202 65)⟩,⟨Z1182,(R Z5088 u86 86),Z1182,Z1182⟩,⟨Z2035,Z5727,Z2035,Z2035⟩,⟨(R u53 Z2817 53),Z6859,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4206,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1372,Z5250,Z1372,Z1372⟩,⟨Z2224,Z5862,Z2224,Z2224⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7070,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u78 Z694 78),Z4416,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u1 Z1663 1),Z5396,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2435,Z6298,Z2435,Z2435⟩,⟨(R u128 (R u124 Z3295 124) 128),(R Z7284 u47 47),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨Z967,Z4648,Z967,Z967⟩,⟨(R u117 Z1905 117),Z5535,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2649,(R Z6562 u30 30),Z2649,Z2649⟩,⟨Z3578,(R Z7527 u30 30),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3589,Z7562,(R u1 Z12 1)⟩,⟨(R u4 Z976 4),Z4656,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1914 117),Z5551,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2662,(R (R Z6589 u31 31) u47 47),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z213 65),Z3806,(R (R Z7773 u31 31) u47 47),(R u65 Z213 65)⟩,⟨(R Z1205 u56 56),(R Z5095 u86 86),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2053 u56 56),Z5733,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u53 Z2822 53),(R Z6871 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4228,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1378,Z5263,Z1378,Z1378⟩,⟨Z2232,(R Z5915 u30 30),Z2232,Z2232⟩,⟨(R u121 Z2981 121),Z7075,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z704 78),Z4472,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u65 Z1700 65),Z5402,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2448,(R Z6316 u31 31),Z2448,Z2448⟩,⟨(R u128 (R u124 Z3307 124) 128),(R Z7402 u31 31),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R Z7654 u31 31),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),Z4686,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1957,(R Z5573 u56 56),Z1957,Z1957⟩,⟨Z2715,Z6654,Z2715,Z2715⟩⟩,⟨⟨(R u15 Z296 15),Z3877,Z7821,(R u15 Z296 15)⟩,⟨(R u121 Z1268 121),(R Z5141 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2073,(R Z5792 u56 56),Z2073,Z2073⟩,⟨(R u128 Z2896 128),Z6938,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u4 Z551 4),Z4290,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1418 u60 60),Z5296,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 Z2276 124),(R Z6018 u47 47),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 Z3040 121),(R Z7133 u30 30),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4509,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,(R Z5450 u56 56),Z1782,Z1782⟩,⟨(R Z2480 u64 64),Z6378,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3376,Z7432,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3719,(R Z7700 u31 31),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1092,(R Z4714 u56 56),Z1092,Z1092⟩,⟨Z1977,Z5678,Z1977,Z1977⟩,⟨(R u117 Z2740 117),(R Z6728 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4134 u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1315,(R Z5173 u86 86),Z1315,Z1315⟩,⟨(R u121 Z2128 121),(R Z5819 u56 56),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2922 57),(R Z6997 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4328,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u77 Z1479 77),Z5334,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u77 Z2336 77),Z6094,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7193 u31 31),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z890,Z4548,Z890,Z890⟩,⟨(R u4 Z1822 4),Z5483,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u128 Z2500 128),Z6462,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3489,(R Z7453 u31 31),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3761,(R (R Z7739 u30 30) u31 31),(R u68 Z166 68)⟩,⟨Z1167,(R (R Z5069 u56 56) u86 86),Z1167,Z1167⟩,⟨Z2021,Z5700,Z2021,Z2021⟩,⟨(R u53 Z2761 53),Z6794,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z387,(R (R Z4175 u56 56) u86 86),Z387,Z387⟩,⟨Z1341,Z5207,Z1341,Z1341⟩,⟨Z2198,(R Z5843 u56 56),Z2198,Z2198⟩,⟨(R u121 Z2942 121),(R Z7024 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 (R u77 Z683 77) 78),Z4388,(R u78 (R u77 Z683 77) 78),(R u78 (R u77 Z683 77) 78)⟩,⟨(R Z1601 u96 96),Z5368,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2382,Z6182,Z2382,Z2382⟩,⟨Z3211,(R Z7259 u31 31),Z3211,Z3211⟩⟩,⟨⟨Z943,Z4624,Z943,Z943⟩,⟨(R u68 Z1860 68),(R Z5504 u56 56),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2607,(R (R Z6534 u30 30) u31 31),Z2607,Z2607⟩,⟨Z3542,Z7479,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3595,(R Z7599 u31 31),(R u1 Z17 1)⟩,⟨(R u4 Z984 4),(R Z4660 u56 56),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1931,(R Z5555 u56 56),Z1931,Z1931⟩,⟨Z2669,Z6602,Z2669,Z2669⟩⟩,⟨⟨Z228,Z3835,(R (R Z7784 u31 31) u47 47),Z228⟩,⟨(R (R Z1230 u86 86) u96 96),(R Z5101 u86 86),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2059,Z5738,Z2059,Z2059⟩,⟨(R u117 Z2836 117),(R Z6892 u31 31),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4238 u56 56),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1388,Z5278,Z1388,Z1388⟩,⟨Z2236,Z5962,Z2236,Z2236⟩,⟨(R u57 Z3012 57),(R Z7079 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z4490,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u42 Z1726 42),Z5410,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R Z2452 u79 79),Z6330,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3335,(R Z7408 u47 47),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3680,Z7661,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),Z4691,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1963,Z5579,Z1963,Z1963⟩,⟨(R u53 Z2724 53),Z6666,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z323,Z3881,(R Z7827 u47 47),Z323⟩,⟨(R u121 Z1276 121),(R Z5158 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2079,(R Z5798 u56 56),Z2079,Z2079⟩,⟨(R u128 Z2900 128),(R Z6943 u47 47),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4298 u56 56),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u124 Z1430 124),Z5302,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2316 u47 47),Z6046,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7139 u31 31),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4518,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1796,Z5456,Z1796,Z1796⟩,⟨(R u128 Z2486 128),Z6402,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3413,Z7439,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3729,Z7708,(R u4 Z148 4)⟩,⟨Z1129,(R Z4719 u56 56),Z1129,Z1129⟩,⟨(R Z2003 u47 47),Z5682,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2744 117),Z6756,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4148 u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1322,(R Z5178 u86 86),Z1322,Z1322⟩,⟨(R u42 Z2145 42),(R Z5824 u56 56),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z2930 121),(R Z7004 u31 31),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 (R u77 Z631 77) 78),Z4344,(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨(R u77 Z1490 77),Z5352,(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R u42 Z2349 42),Z6122,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3158,(R Z7199 u47 47),Z3158,Z3158⟩⟩,⟨⟨(R Z911 u86 86),Z4596,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1831 4),Z5488,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6482 u47 47),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3498,(R Z7457 u31 31),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3778,(R Z7750 u30 30),(R u68 Z170 68)⟩,⟨Z1175,(R Z5074 u86 86),Z1175,Z1175⟩,⟨Z2025,Z5718,Z2025,Z2025⟩,⟨(R u117 Z2781 117),Z6831,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z4184 u86 86),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R Z1363 u31 31),Z5224,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2216,(R Z5849 u56 56),Z2216,Z2216⟩,⟨Z2946,Z7032,Z2946,Z2946⟩⟩,⟨⟨(R u78 (R u77 Z687 77) 78),Z4400,(R u78 (R u77 Z687 77) 78),(R u78 (R u77 Z687 77) 78)⟩,⟨(R u32 Z1623 32),Z5388,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u78 Z2390 78),Z6210,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),Z7266,(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z952,(R Z4633 u56 56),Z952,Z952⟩,⟨(R u53 Z1874 53),Z5523,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2611,(R Z6546 u30 30),Z2611,Z2611⟩,⟨Z3563,(R Z7486 u47 47),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R Z7620 u47 47),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),Z4670,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1941,Z5561,Z1941,Z1941⟩,⟨Z2693,(R Z6618 u47 47),Z2693,Z2693⟩⟩,⟨⟨Z251,Z3854,(R (R Z7791 u31 31) u47 47),Z251⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z5111 u56 56) u86 86),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2064,(R Z5743 u56 56),Z2064,Z2064⟩,⟨(R u117 Z2846 117),(R Z6907 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z535,Z4248,Z535,Z535⟩,⟨Z1392,Z5285,Z1392,Z1392⟩,⟨Z2240,Z5986,Z2240,Z2240⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7119 u31 31),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4496,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1750,Z5417,Z1750,Z1750⟩,⟨Z2467,Z6342,Z2467,Z2467⟩,⟨Z3351,(R Z7420 u47 47),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3691,Z7678,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4696 u56 56),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1969,Z5586,Z1969,Z1969⟩,⟨(R u53 Z2729 53),Z6682,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3885,(R Z7837 u47 47),(R Z332 u79 79)⟩,⟨Z1282,(R Z5163 u86 86),Z1282,Z1282⟩,⟨Z2083,Z5805,Z2083,Z2083⟩,⟨Z2904,Z6965,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z566 4),Z4310,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1447,(R Z5309 u56 56),Z1447,Z1447⟩,⟨(R (R Z2321 u13 13) u47 47),(R Z6062 u30 30),(R (R Z2321 u13 13) u47 47),(R (R Z2321 u13 13) u47 47)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7148,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z871,Z4528,Z871,Z871⟩,⟨Z1805,Z5463,Z1805,Z1805⟩,⟨Z2491,Z6418,Z2491,Z2491⟩,⟨Z3427,(R (R Z7444 u30 30) u31 31),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3737,(R Z7727 u47 47),(R u4 Z157 4)⟩,⟨(R Z1155 u31 31),Z4731,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2008,Z5687,Z2008,Z2008⟩,⟨(R u117 Z2749 117),Z6781,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4159 u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1329,(R (R Z5183 u56 56) u86 86),Z1329,Z1329⟩,⟨(R u42 Z2151 42),Z5830,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2934 121),Z7010,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 (R u77 Z635 77) 78),(R Z4354 u56 56),(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,⟨(R u78 Z1536 78),Z5358,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u42 Z2354 42),Z6138,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7224 u47 47),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z916 u86 86),(R Z4605 u56 56),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1837 4),Z5493,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6502,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3527,Z7462,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3789,(R (R Z7756 u30 30) u47 47),(R u68 Z174 68)⟩,⟨Z1179,(R (R Z5084 u56 56) u86 86),Z1179,Z1179⟩,⟨Z2029,Z5724,Z2029,Z2029⟩,⟨(R u117 Z2787 117),(R (R Z6845 u30 30) u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4194,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1368,(R Z5231 u56 56),Z1368,Z1368⟩,⟨Z2221,Z5856,Z2221,Z2221⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7044 u31 31),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4408 u56 56),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5392,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2429,(R Z6224 u47 47),Z2429,Z2429⟩,⟨(R u128 Z3247 128),(R Z7275 u47 47),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z961,Z4642,Z961,Z961⟩,⟨(R u53 Z1891 53),Z5530,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2635,(R (R Z6557 u30 30) u47 47),Z2635,Z2635⟩,⟨Z3570,Z7518,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R Z7646 u30 30),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),Z4674,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1949,Z5567,Z1949,Z1949⟩,⟨(R u124 Z2700 124),Z6638,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R Z277 u86 86),Z3873,Z7804,(R Z277 u86 86)⟩,⟨(R u57 Z1248 57),(R (R Z5134 u56 56) u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2068,Z5752,Z2068,Z2068⟩,⟨Z2891,(R Z6914 u47 47),Z2891,Z2891⟩⟩,⟨⟨(R Z544 u79 79),Z4256,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 Z1399 32),Z5290,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u42 Z2253 42),Z6002,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u121 Z3036 121),(R (R Z7128 u30 30) u31 31),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z799 78),Z4505,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1763 u106 106),Z5425,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2476 u47 47),(R Z6362 u30 30),(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3357,Z7428,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3712,(R Z7692 u30 30),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1070 u86 86),Z4705,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1973,Z5662,Z1973,Z1973⟩,⟨(R u53 Z2736 53),Z6716,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4122 u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1310 u30 30),(R (R Z5168 u56 56) u86 86),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u121 Z2121 121),(R Z5812 u56 56),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2917 57),(R Z6973 u31 31),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4324,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1472 u13 13) u30 30),(R Z5323 u56 56),(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨(R u77 Z2328 77),Z6078,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7188,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z882,Z4536,Z882,Z882⟩,⟨Z1815,Z5479,Z1815,Z1815⟩,⟨(R u128 Z2496 128),Z6442,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3462,(R Z7448 u30 30),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3756,(R (R Z7735 u30 30) u31 31),(R u68 Z162 68)⟩,⟨Z1161,(R Z5061 u86 86),Z1161,Z1161⟩,⟨Z2013,Z5692,Z2013,Z2013⟩,⟨Z2753,Z6787,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z377 68),(R Z4167 u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1337,(R Z5192 u86 86),Z1337,Z1337⟩,⟨(R u42 Z2159 42),Z5838,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u121 Z2938 121),Z7018,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 (R u77 Z679 77) 78),Z4366,(R u78 (R u77 Z679 77) 78),(R u78 (R u77 Z679 77) 78)⟩,⟨Z1592,Z5364,Z1592,Z1592⟩,⟨Z2362,(R Z6158 u47 47),Z2362,Z2362⟩,⟨(R u128 Z3196 128),(R Z7245 u47 47),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z935,Z4614,Z935,Z935⟩,⟨(R u68 Z1853 68),Z5498,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2582,Z6518,Z2582,Z2582⟩,⟨Z3534,Z7470,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),Z3799,(R Z7764 u30 30),(R u77 (R u65 Z206 65) 77)⟩,⟨(R u32 Z1184 32),(R Z5090 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2039,(R Z5728 u56 56),Z2039,Z2039⟩,⟨(R u53 Z2818 53),(R Z6860 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z440,Z4210,Z440,Z440⟩,⟨Z1373,Z5251,Z1373,Z1373⟩,⟨Z2225,(R Z5864 u56 56),Z2225,Z2225⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7071,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 Z695 78),Z4417,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1689 65),Z5397,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2438,Z6302,Z2438,Z2438⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z7287 u47 47),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z968,Z4650,Z968,Z968⟩,⟨(R u117 Z1907 117),Z5537,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2658,(R Z6570 u31 31),Z2658,Z2658⟩,⟨Z3579,(R (R Z7528 u30 30) u47 47),Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35021 ok35021)
