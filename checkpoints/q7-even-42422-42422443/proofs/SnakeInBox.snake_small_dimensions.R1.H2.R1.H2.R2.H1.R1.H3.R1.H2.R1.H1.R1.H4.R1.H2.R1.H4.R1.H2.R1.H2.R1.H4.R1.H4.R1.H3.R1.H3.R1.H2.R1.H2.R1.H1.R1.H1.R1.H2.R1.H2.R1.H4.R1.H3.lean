import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s23017 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139646903238740) (lf 90117) (lf 90117)) (node (lf 15637749925) (lf 8855464095949909688410) (lf 15637749925) (lf 15637749925)) (node (lf 16577716441) (lf 7305793446681575456800) (lf 16577716441) (lf 16577716441)) (lf 14093884496544902529118)) (node (node (lf 1812062219) (lf 981897974504865836) (lf 1812062219) (lf 1812062219)) (node (lf 31339772698647) (lf 1022424877485293588) (lf 31339772698647) (lf 31339772698647)) (node (lf 1876195) (lf 8191327254005001420868) (lf 1876195) (lf 1876195)) (lf 3457325)) (node (node (lf 1252030384833748998) (lf 8486529194683838267446) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 97926681115941660810297348) (lf 140752723574840) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1941731) (lf 3457381)) (node (node (lf 14966595727) (lf 1080976068271833164) (lf 14966595727) (lf 14966595727)) (node (lf 8707854109071898132676) (lf 1153035863346249742) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974965) (lf 981884783385329718))) (node (node (node (lf 1335431) (lf 1144039658134208517) (lf 1335431) (lf 1335431)) (node (lf 4228259879) (lf 1080989263216902244) (lf 4228259879) (lf 4228259879)) (node (lf 1108007568218308758) (lf 7969876235535350530084) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 2105584)) (node (node (lf 9887797121270329483268) (lf 1080990361923141676) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1515577) (lf 1022418280818081818) (lf 1515577) (lf 1515577)) (node (lf 57731273252903) (lf 999920078051590232) (lf 57731273252903) (lf 57731273252903)) (lf 3350935)) (node (node (lf 5973155865) (lf 1026932871938015290) (lf 5973155865) (lf 5973155865)) (node (lf 8486430125394151096454) (lf 140752723689542) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8389533805) (lf 3457393)) (node (node (lf 999903581619536014) (lf 1080976069077368908) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 114912858267791) (lf 1153025968144105492) (lf 114912858267791) (lf 114912858267791)) (lf 2023651) (lf 9060384826))) (node (node (node (lf 122887) (lf 1144046255808168048) (lf 122887) (lf 122887)) (node (lf 925745) (lf 1022399588180606988) (lf 925745) (lf 925745)) (node (lf 9224371956933029675162) (lf 1153025970023153712) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178765)) (node (node (lf 5435957261) (lf 100063611666486) (lf 5435957261) (lf 5435957261)) (node (lf 516151) (lf 1022435873407041568) (lf 516151) (lf 516151)) (lf 66527500754985) (lf 3375437)) (node (node (lf 1269907) (lf 126450682986554) (lf 1269907) (lf 1269907)) (node (lf 14027399365) (lf 140753059471464) (lf 14027399365) (lf 14027399365)) (lf 8523735143) (lf 3375485)) (node (node (lf 15369281699) (lf 9371972923417646891086) (lf 15369281699) (lf 15369281699)) (node (lf 5436448841) (lf 1153030366324899862) (lf 5436448841) (lf 5436448841)) (lf 2023543) (lf 112159246417996))) (node (node (node (lf 1384583) (lf 1080963973643681836) (lf 1384583) (lf 1384583)) (node (lf 1466515) (lf 1022399588314824718) (lf 1466515) (lf 1466515)) (node (lf 17114587355) (lf 1153035866164822072) (lf 17114587355) (lf 17114587355)) (lf 3326229)) (node (node (lf 1812127763) (lf 927841586850152502) (lf 1812127763) (lf 1812127763)) (node (lf 1441185969377509408) (lf 1022425978204897318) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 8855486620552901755048) (lf 3277145)) (node (node (lf 1319061) (lf 126451891093562) (lf 1319061) (lf 1319061)) (node (lf 13758980235) (lf 1153035863212032012) (lf 13758980235) (lf 13758980235)) (lf 13577312605488510795824) (lf 8925954092)) (node (node (lf 2751782949) (lf 1035953265466703956) (lf 2751782949) (lf 2751782949)) (node (lf 1728595) (lf 8191291202118238208026) (lf 1728595) (lf 1728595)) (lf 13872496543863466164280) (lf 113258019799047)))) (node (node (node (node (lf 155655) (lf 119855828107354) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 8855473103149164445786) (lf 1400875) (lf 1400875)) (node (lf 14967005383) (lf 990900780410650656) (lf 14967005383) (lf 14967005383)) (lf 115457101795695841518534718)) (node (node (lf 11476770955) (lf 131948912214060) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730988573316399126) (lf 1044959918052671508) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1876069) (lf 1153035867104346182) (lf 1876069) (lf 1876069)) (lf 3440943)) (node (node (lf 1237139) (lf 8855473083357955145782) (lf 1237139) (lf 1237139)) (node (lf 1026930679425286276) (lf 140752723623998) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1958115) (lf 3457383)) (node (node (lf 14966546583) (lf 8412697194487219961932) (lf 14966546583) (lf 14966546583)) (node (lf 8707854107422429315212) (lf 1153043559927758862) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974947) (lf 1035927978913873974))) (node (node (node (lf 1597603) (lf 126452897874022) (lf 1597603) (lf 1597603)) (node (lf 4228210703) (lf 1144039658134405220) (lf 4228210703) (lf 4228210703)) (node (lf 12691900403601361141784) (lf 8560081975002093977638) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3293443)) (node (node (lf 1171471) (lf 131949449314348) (lf 1171471) (lf 1171471)) (node (lf 11511308765289750265880) (lf 1022435873004388378) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 128108608413863) (lf 140752388325470) (lf 128108608413863) (lf 128108608413863)) (lf 3522881)) (node (node (lf 12416393365) (lf 112158508154938) (lf 12416393365) (lf 12416393365)) (node (lf 5973286983) (lf 1022439175163199568) (lf 5973286983) (lf 5973286983)) (lf 7315693613) (lf 3391859)) (node (node (lf 270353) (lf 1144026463994871884) (lf 270353) (lf 270353)) (node (lf 8781650092566125297862) (lf 140752253517844) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1859795) (lf 126452763508794))) (node (node (node (lf 1171591) (lf 9060712568) (lf 1171591) (lf 1171591)) (node (lf 11879645328) (lf 1022418279878557708) (lf 11879645328) (lf 11879645328)) (node (lf 14832853197) (lf 7969930285327948841008) (lf 14832853197) (lf 14832853197)) (lf 3293453)) (node (node (lf 9731956877) (lf 918834385179476022) (lf 9731956877) (lf 9731956877)) (node (lf 69823216705591) (lf 140752723378208) (lf 69823216705591) (lf 69823216705591)) (lf 66527500738601) (lf 3359055)) (node (node (lf 14698111115) (lf 139646433132602) (lf 14698111115) (lf 14698111115)) (node (lf 15638077641) (lf 1153003977374351372) (lf 15638077641) (lf 15638077641)) (lf 1040495) (lf 3473789)) (node (node (lf 3691323431) (lf 1080977168320561230) (lf 3691323431) (lf 3691323431)) (node (lf 101553901283135817486237712) (lf 1153040261929697302) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 8523800679) (lf 112159112527948))) (node (node (node (lf 1384581) (lf 112155286781996) (lf 1384581) (lf 1384581)) (node (lf 1466517) (lf 1022413881966198798) (lf 1466517) (lf 1466517)) (node (lf 17114587343) (lf 1153029269497610302) (lf 17114587343) (lf 17114587343)) (lf 3277079)) (node (node (lf 10403111059) (lf 1026920777310175286) (lf 10403111059) (lf 10403111059)) (node (lf 13356277955) (lf 1044959919260631078) (lf 13356277955) (lf 13356277955)) (lf 909421) (lf 3473755)) (node (node (lf 1810593) (lf 131949717749818) (lf 1810593) (lf 1810593)) (node (lf 14698504387) (lf 1153049057351761932) (lf 14698504387) (lf 14698504387)) (lf 132507191877809) (lf 126450682658821)) (node (node (lf 3288670245) (lf 1144039658134208596) (lf 3288670245) (lf 3288670245)) (node (lf 1728707) (lf 140752253567002) (lf 1728707) (lf 1728707)) (lf 1024123) (lf 1144027564110495822)))) (node (node (node (node (lf 548883) (lf 1144034161180262490) (lf 548883) (lf 548883)) (node (lf 3959775243) (lf 1080983765390327898) (lf 3959775243) (lf 3959775243)) (node (lf 14966907031) (lf 1153035864554209312) (lf 14966907031) (lf 14966907031)) (lf 9445881521099734106302)) (node (node (lf 13624270987) (lf 1026940568519524396) (lf 13624270987) (lf 13624270987)) (node (lf 100617327796375) (lf 1022424877619511318) (lf 100617327796375) (lf 100617327796375)) (node (lf 107598678076771388835266596) (lf 990910679236673616) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424567)) (node (node (lf 2214797335) (lf 1080963974181027894) (lf 2214797335) (lf 2214797335)) (node (lf 12027628456416746422278) (lf 124809335308356) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1859787) (lf 3391851)) (node (node (lf 12819030159) (lf 9371927886321861476428) (lf 12819030159) (lf 12819030159)) (node (lf 52232238784583) (lf 1153009475469443092) (lf 52232238784583) (lf 52232238784583)) (lf 811059) (lf 100064484622390))) (node (node (node (lf 172037) (lf 1144040757645852677) (lf 172037) (lf 172037)) (node (lf 11142328850567661961254) (lf 126452159676518) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 52232909840411) (lf 1153030367398641702) (lf 52232909840411) (lf 52232909840411)) (lf 3547567)) (node (node (lf 927820697673220230) (lf 139646433427500) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11585104751532957909034) (lf 1022407286104293408) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 9076843046387410583718) (lf 3227973)) (node (node (lf 14564139161) (lf 1026933971449659450) (lf 14564139161) (lf 14564139161)) (node (lf 7047028805) (lf 1022439175700070488) (lf 7047028805) (lf 7047028805)) (lf 16175177957) (lf 3408249)) (node (node (lf 11208532131) (lf 113258019848270) (lf 11208532131) (lf 11208532131)) (node (lf 8781650092566125265038) (lf 7969714098252183502870) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2007157) (lf 131950455947322))) (node (node (node (lf 204807) (lf 139646903238780) (lf 204807) (lf 204807)) (node (lf 131953274978448) (lf 1022431474018287628) (lf 131953274978448) (lf 131953274978448)) (node (lf 8523604059) (lf 999920075367235632) (lf 8523604059) (lf 8523604059)) (lf 3244303)) (node (node (lf 14026940557) (lf 8855355989767643299894) (lf 14026940557) (lf 14026940557)) (node (lf 17047216310) (lf 1022424878559035428) (lf 17047216310) (lf 17047216310)) (lf 132506789404901) (lf 3244369)) (node (node (lf 14832378011) (lf 119854821228602) (lf 14832378011) (lf 14832378011)) (node (lf 5167996995) (lf 7674638245168773726220) (lf 5167996995) (lf 5167996995)) (lf 16175194319) (lf 3383707)) (node (node (lf 127005875314855) (lf 1144027563506466894) (lf 127005875314855) (lf 127005875314855)) (node (lf 132505178595473) (lf 1153049058022850582) (lf 132505178595473) (lf 132505178595473)) (lf 2089207) (lf 1144026464464650316))) (node (node (node (lf 1646737) (lf 126450682773548) (lf 1646737) (lf 1646737)) (node (lf 12416491669) (lf 1022431474152505358) (lf 12416491669) (lf 12416491669)) (node (lf 5973352481) (lf 1153040264614051902) (lf 5973352481) (lf 5973352481)) (lf 3244315)) (node (node (lf 10182981044251920580612) (lf 100063880314934) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1613893) (lf 124809335144496) (lf 1613893) (lf 1613893)) (lf 909411) (lf 3375457)) (node (node (lf 1810573) (lf 139646433460282) (lf 1810573) (lf 1810573)) (node (lf 12249124497688531386436) (lf 1153009475066789902) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 132506789224625) (lf 8926461996)) (node (node (lf 7046832169) (lf 1144040757645852756) (lf 7046832169) (lf 7046832169)) (node (lf 12544308436063486623764) (lf 7674638256163890004000) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2089211) (lf 125353251864660)))) (node (node (node (node (lf 1335429) (lf 125352647884805) (lf 1335429) (lf 1335429)) (node (lf 11068532859376786292772) (lf 1144034160576233562) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 999917878626533526) (lf 140752253616160) (lf 999917878626533526) (lf 999917878626533526)) (lf 17249059056)) (node (node (lf 42334217674763) (lf 1144034160575987756) (lf 42334217674763) (lf 42334217674763)) (node (lf 9076653869361651925142) (lf 140754333909014) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8707908163813707907236) (lf 1044956073788506192) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440955)) (node (node (lf 3825410069) (lf 1144014369366966326) (lf 3825410069) (lf 3825410069)) (node (lf 15503794375) (lf 1022435875957178438) (lf 15503794375) (lf 15503794375)) (lf 1663147) (lf 3285391)) (node (node (lf 855771900466610318) (lf 1035940072535146572) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 52232104501263) (lf 8191147083631627206676) (lf 52232104501263) (lf 52232104501263)) (lf 2056437) (lf 1144014369366392839))) (node (node (node (lf 1220741) (lf 131950456012912) (lf 1220741) (lf 1220741)) (node (lf 1450033) (lf 1144046255204139120) (lf 1450033) (lf 1450033)) (node (lf 12765696388194831515674) (lf 1153043561538371622) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227913)) (node (node (lf 3288473615) (lf 100061195747382) (lf 3288473615) (lf 3288473615)) (node (lf 1564735) (lf 1022421579755667488) (lf 1564735) (lf 1564735)) (lf 66527500755045) (lf 3211591)) (node (node (lf 1270046982567772170) (lf 113258019799098) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 13490512069) (lf 127558584336488) (lf 13490512069) (lf 13490512069)) (lf 7584211047) (lf 3506553)) (node (node (lf 1351717) (lf 9371927887421373104206) (lf 1351717) (lf 1351717)) (node (lf 62127843434573) (lf 1153018271696814102) (lf 62127843434573) (lf 62127843434573)) (lf 8389566565) (lf 139646903238714))) (node (node (node (lf 79791760605869320014184452) (lf 927841584031383596) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959840803) (lf 1044959917515800588) (lf 3959840803) (lf 3959840803)) (node (lf 17114587355) (lf 1153049059767681072) (lf 17114587355) (lf 17114587355)) (lf 3195157)) (node (node (lf 1204243) (lf 927841584434233398) (lf 1204243) (lf 1204243)) (node (lf 3825606689) (lf 140752723410980) (lf 3825606689) (lf 3825606689)) (lf 132506789388489) (lf 3391829)) (node (node (lf 1269901) (lf 125352379449402) (lf 1269901) (lf 1269901)) (node (lf 6107521035) (lf 1153022669072302092) (lf 6107521035) (lf 6107521035)) (lf 1974385) (lf 3506559)) (node (node (lf 8486322021408760414342) (lf 1080983764853276756) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 941365585509941392) (lf 1153022670011826202) (lf 941365585509941392) (lf 941365585509941392)) (lf 2023607) (lf 1080977169192976462))) (node (node (node (lf 7379454317793767374980) (lf 1026932871938015276) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16443023509) (lf 140754333843470) (lf 16443023509) (lf 16443023509)) (node (lf 827491) (lf 990900782826569796) (lf 827491) (lf 827491)) (lf 3309861)) (node (node (lf 1253525) (lf 8855419040162426601526) (lf 1253525) (lf 1253525)) (node (lf 55531042054213) (lf 1022424879901212728) (lf 55531042054213) (lf 55531042054213)) (lf 811051) (lf 3514795)) (node (node (lf 10805764239) (lf 927853681746493516) (lf 10805764239) (lf 10805764239)) (node (lf 121510062301381) (lf 1153022669206519822) (lf 121510062301381) (lf 121510062301381)) (lf 8892402629997261095088) (lf 100064484081718)) (node (node (lf 12416524455) (lf 8322482260) (lf 12416524455) (lf 12416524455)) (node (lf 14967054547) (lf 7969822190140798730272) (lf 14967054547) (lf 14967054547)) (lf 208915598884980) (lf 9060679764))))) (node (node (node (node (node (lf 155653) (lf 139646433132551) (lf 155653) (lf 155653)) (node (lf 12416589993) (lf 1026940569861783642) (lf 12416589993) (lf 12416589993)) (node (lf 14967054487) (lf 990899680899006496) (lf 14967054487) (lf 14967054487)) (lf 14093884496544902529086)) (node (node (lf 5033385995) (lf 1144027563506122796) (lf 5033385995) (lf 5033385995)) (node (lf 34638307581975) (lf 1022431474555158548) (lf 34638307581975) (lf 34638307581975)) (node (lf 1892579) (lf 1153040265016705092) (lf 1892579) (lf 1892579)) (lf 3522861)) (node (node (lf 1252030384766599174) (lf 1026920778652483638) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 125907840311491) (lf 1022424880303865918) (lf 125907840311491) (lf 125907840311491)) (lf 2056429) (lf 3506533)) (node (node (lf 14966841505) (lf 112158239785036) (lf 14966841505) (lf 14966841505)) (node (lf 8117504253868195217548) (lf 1153040261392826382) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 958563) (lf 1026920779524898870))) (node (node (node (lf 1597575) (lf 1144039658604183652) (lf 1597575) (lf 1597575)) (node (lf 3288653839) (lf 9372026978707803340900) (lf 3288653839) (lf 3288653839)) (node (lf 1777753) (lf 7969930278730879074340) (lf 1777753) (lf 1777753)) (lf 3162371)) (node (node (lf 13758472331) (lf 126451891093548) (lf 13758472331) (lf 13758472331)) (node (lf 8120639543) (lf 1022421579353014298) (lf 8120639543) (lf 8120639543)) (node (lf 108203214782563847118798918) (lf 140752254074968) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375425)) (node (node (lf 10805780631) (lf 1035940071326974010) (lf 10805780631) (lf 10805780631)) (node (lf 1646665) (lf 1022435876628267088) (lf 1646665) (lf 1646665)) (lf 7584194605) (lf 3482023)) (node (node (lf 999903581216882830) (lf 9372026965513663807564) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 122609573945487) (lf 1153030366190682132) (lf 122609573945487) (lf 122609573945487)) (lf 2023635) (lf 119855693643834))) (node (node (node (lf 188423) (lf 8322482181) (lf 188423) (lf 188423)) (node (lf 3288702993) (lf 1022401787203895308) (lf 3288702993) (lf 3288702993)) (node (lf 9224371956933029609626) (lf 7969876242132420296752) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195149)) (node (node (lf 3288604689) (lf 100063880101942) (lf 3288604689) (lf 3288604689)) (node (lf 8523341879) (lf 124809335013408) (lf 8523341879) (lf 8523341879)) (lf 66528037642341) (lf 3391821)) (node (node (lf 1269899) (lf 131948912214074) (lf 1269899) (lf 1269899)) (node (lf 14564270277) (lf 1152999579327774732) (lf 14564270277) (lf 14564270277)) (lf 7449927759) (lf 3391869)) (node (node (lf 15369314469) (lf 8855473096552094679118) (lf 15369314469) (lf 15369314469)) (node (lf 7583965261) (lf 7969930271034297679894) (lf 7583965261) (lf 7583965261)) (lf 8523817079) (lf 981896874993221637))) (node (node (node (lf 1646727) (lf 100063611633708) (lf 1646727) (lf 1646727)) (node (lf 12282388643) (lf 1022405085873045518) (lf 12282388643) (lf 12282388643)) (node (lf 17114587343) (lf 140752253812792) (lf 17114587343) (lf 17114587343)) (lf 3162391)) (node (node (lf 3422773267) (lf 927841587118587958) (lf 3422773267) (lf 3422773267)) (node (lf 1597507) (lf 1022431475763118118) (lf 1597507) (lf 1597507)) (lf 1049465172316979368) (lf 3359067)) (node (node (lf 14832378005) (lf 126452159529018) (lf 14832378005) (lf 14832378005)) (node (lf 13893198019) (lf 1153040261258608652) (lf 13893198019) (lf 13893198019)) (lf 13577312604388730732592) (lf 113258757996588)) (node (node (lf 3288670247) (lf 1080989262411497556) (lf 3288670247) (lf 3288670247)) (node (lf 6107603027) (lf 1153035864151556122) (lf 6107603027) (lf 6107603027)) (lf 13872496543863466033208) (lf 113258758373454)))) (node (node (node (node (lf 548871) (lf 119855693922394) (lf 548871) (lf 548871)) (node (lf 368683) (lf 1035947769116541018) (lf 368683) (lf 368683)) (node (lf 14967005335) (lf 8560181050895361425440) (lf 14967005335) (lf 14967005335)) (lf 141304358953151)) (node (node (lf 13624254603) (lf 8053751852) (lf 13624254603) (lf 13624254603)) (node (lf 105015777091735) (lf 140752723279892) (lf 105015777091735) (lf 105015777091735)) (node (lf 57731139018789) (lf 1153040265150922822) (lf 57731139018789) (lf 57731139018789)) (lf 3457327)) (node (node (lf 1499287) (lf 1035927977907241014) (lf 1499287) (lf 1499287)) (node (lf 1026932878448541828) (lf 1022425980218163268) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2056431) (lf 3260777)) (node (node (lf 12819062927) (lf 8486484170782192386124) (lf 12819062927) (lf 12819062927)) (node (lf 8707854109071898083468) (lf 1153049057485979662) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 974931) (lf 1080963975053443126))) (node (node (node (lf 7158066364012550996100) (lf 126452159528965) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228177935) (lf 1080990362460094566) (lf 4228177935) (lf 4228177935)) (node (lf 14564262040) (lf 1153018272770555942) (lf 14564262040) (lf 14564262040)) (lf 3416479)) (node (node (lf 9961593089371192508422) (lf 131949717749804) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12416639145) (lf 1044959918455324698) (lf 12416639145) (lf 12416639145)) (node (lf 9076870068535266394310) (lf 140753059414120) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3547567)) (node (node (lf 14563877013) (lf 1144026463994478650) (lf 14563877013) (lf 14563877013)) (node (lf 7047028807) (lf 1044959922079203408) (lf 7047028807) (lf 7047028807)) (lf 8389501005) (lf 3424627)) (node (node (lf 1319065) (lf 1026933971449708622) (lf 1319065) (lf 1319065)) (node (lf 8191291231262545068174) (lf 1153043560330412052) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1859763) (lf 126450682773511))) (node (node (node (lf 1237127) (lf 139646433427461) (lf 1237127) (lf 1237127)) (node (lf 16107577512) (lf 1022421578413490188) (lf 16107577512) (lf 16107577512)) (node (lf 14832845004) (lf 990906279042613296) (lf 14832845004) (lf 14832845004)) (lf 3326221)) (node (node (lf 11879456911) (lf 8043699250522946633782) (lf 11879456911) (lf 11879456911)) (node (lf 8523341883) (lf 140754333990944) (lf 8523341883) (lf 8523341883)) (lf 108807456308923179341512744) (lf 3457359)) (node (node (lf 10805797013) (lf 1026940568519524410) (lf 10805797013) (lf 10805797013)) (node (lf 15638143177) (lf 6493974566855176880140) (lf 15638143177) (lf 15638143177)) (lf 909391) (lf 3506557)) (node (node (lf 6912663591) (lf 1080977168588996686) (lf 6912663591) (lf 6912663591)) (node (lf 132505178595533) (lf 999920073622405142) (lf 132505178595533) (lf 132505178595533)) (lf 8523800631) (lf 112158508154887))) (node (node (node (lf 1646725) (lf 5637619756) (lf 1646725) (lf 1646725)) (node (lf 1515685) (lf 1022418280012775438) (lf 1515685) (lf 1515685)) (node (lf 6376071249) (lf 1153030369009254462) (lf 6376071249) (lf 6376071249)) (lf 3326231)) (node (node (lf 7748434236364146507923) (lf 1035927976699134006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13624713411) (lf 140752723427366) (lf 13624713411) (lf 13624713411)) (lf 893027) (lf 3490139)) (node (node (lf 1220749) (lf 1144046255204073530) (lf 1220749) (lf 1220749)) (node (lf 14698504331) (lf 1153002877996924942) (lf 14698504331) (lf 14698504331)) (lf 132507057660081) (lf 126452897726508)) (node (node (lf 3825541157) (lf 1080990361923141716) (lf 3825541157) (lf 3825541157)) (node (lf 1728659) (lf 1153043560733065242) (lf 1728659) (lf 1728659)) (lf 1040507) (lf 119852807913477)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353252028516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476942986) (lf 1080983765658763354) (lf 11476942986) (lf 11476942986)) (node (lf 16577716375) (lf 990910676015448096) (lf 16577716375) (lf 16577716375)) (lf 9445881521099733975230)) (node (node (lf 11476885643) (lf 1080983764853276716) (lf 11476885643) (lf 11476885643)) (node (lf 105015642742935) (lf 1022425977131155478) (lf 105015642742935) (lf 105015642742935)) (node (lf 128108474179749) (lf 8560262142076933308496) (lf 128108474179749) (lf 128108474179749)) (lf 3309881)) (node (node (lf 3825410071) (lf 1080963974449463350) (lf 3825410071) (lf 3825410071)) (node (lf 98531217785703672605851654) (lf 1044959921273897028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1859755) (lf 3441003)) (node (node (lf 14966513807) (lf 8486529206778466173004) (lf 14966513807) (lf 14966513807)) (node (lf 44535523106831) (lf 1153011674492731412) (lf 44535523106831) (lf 44535523106831)) (lf 679987) (lf 100063880069127))) (node (node (node (lf 303109) (lf 1144040757645852679) (lf 303109) (lf 303109)) (node (lf 11142328850567661961230) (lf 1144040757646000230) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 12765696389844703002698) (lf 7969930279830390702118) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3383707)) (node (node (lf 1187857) (lf 139646433460268) (lf 1187857) (lf 1187857)) (node (lf 11585104751532957909018) (lf 1022408385615937568) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 9076870067985174806694) (lf 3260741)) (node (node (lf 1269787) (lf 1035941170838618170) (lf 1269787) (lf 1269787)) (node (lf 5973352521) (lf 1044959922616074328) (lf 5973352521) (lf 5973352521)) (lf 16175177933) (lf 3424633)) (node (node (lf 11476967587) (lf 1144027563506171982) (lf 11476967587) (lf 11476967587)) (node (lf 8781650092016033906830) (lf 990879889018322966) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8389599349) (lf 8926462010))) (node (node (node (lf 598023) (lf 139647037456508) (lf 598023) (lf 598023)) (node (lf 131953274978448) (lf 1022435872064864268) (lf 131953274978448) (lf 131953274978448)) (node (lf 8523604047) (lf 1044956071641022512) (lf 8523604047) (lf 8523604047)) (lf 3260687)) (node (node (lf 11879587985) (lf 918834387595395126) (lf 11879587985) (lf 11879587985)) (node (lf 4228325425) (lf 1022431475628900388) (lf 4228325425) (lf 4228325425)) (lf 128108608659625) (lf 3260753)) (node (node (lf 10403094669) (lf 119855089664058) (lf 10403094669) (lf 10403094669)) (node (lf 6107537483) (lf 1153018271025725452) (lf 6107537483) (lf 6107537483)) (lf 17114718439) (lf 3408255)) (node (node (lf 127005875298467) (lf 1144027563506499662) (lf 127005875298467) (lf 127005875298467)) (node (lf 132505178579145) (lf 990879889286758426) (lf 132505178579145) (lf 132505178579145)) (lf 17114783927) (lf 1144026463994478599))) (node (node (node (lf 1384601) (lf 8053538860) (lf 1384601) (lf 1384601)) (node (lf 16443187349) (lf 124809334865934) (lf 16443187349) (lf 16443187349)) (node (lf 193520355442768) (lf 140752253861950) (lf 193520355442768) (lf 193520355442768)) (lf 3277083)) (node (node (lf 1243039678052057092) (lf 1144014369366638646) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 55531042021443) (lf 1044959919931719728) (lf 55531042021443) (lf 55531042021443)) (lf 909387) (lf 3408225)) (node (node (lf 990879889287708812) (lf 8043708269816829296716) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12249124497688531386380) (lf 1153011674090078222) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 141303419117745) (lf 8926494764)) (node (node (lf 7046897705) (lf 131949449314388) (lf 7046897705) (lf 7046897705)) (node (lf 102762974708232082422267924) (lf 7969786161343779700768) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2056411) (lf 126450682986501)))) (node (node (node (node (lf 1597573) (lf 125353252061284) (lf 1597573) (lf 1597573)) (node (lf 11068532859376786292748) (lf 1144034160576266330) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1108007568621060246) (lf 1153043561135718432) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 2105598)) (node (node (lf 9887652990688889487364) (lf 125352379449388) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9076626847213796245654) (lf 1022405086678351898) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003056068993060733092) (lf 140752254009424) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3473723)) (node (node (lf 5972893717) (lf 927853678659469370) (lf 5972893717) (lf 5972893717)) (node (lf 13893165251) (lf 124809335324742) (lf 13893165251) (lf 13893165251)) (lf 9224444023323630321834) (lf 3375473)) (node (node (lf 999887088542466190) (lf 1035940072803582028) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 100949364644900102929465358) (lf 1153018271562596372) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2007267) (lf 112159112134714))) (node (node (node (lf 1351813) (lf 131950321827952) (lf 1351813) (lf 1351813)) (node (lf 401453) (lf 1144046255204171888) (lf 401453) (lf 401453)) (node (lf 122610379350219) (lf 7969822198936891752496) (lf 122610379350219) (lf 122610379350219)) (lf 3260681)) (node (node (lf 5435957263) (lf 981884780365168694) (lf 5435957263) (lf 5435957263)) (node (lf 4228341815) (lf 1022424878290599968) (lf 4228341815) (lf 4228341815)) (lf 57731273498665) (lf 3227975)) (node (node (lf 1270064574753816586) (lf 1144027563506122810) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 14027399367) (lf 17181728988) (lf 14027399367) (lf 14027399367)) (lf 8523751535) (lf 3539321)) (node (node (lf 55528357437477) (lf 8855464089352839921742) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436465225) (lf 1153022669743390742) (lf 5436465225) (lf 5436465225)) (lf 8389566549) (lf 112155823800325))) (node (node (node (lf 1106053) (lf 100061195714604) (lf 1106053) (lf 1106053)) (node (lf 3959840787) (lf 140752723214348) (lf 3959840787) (lf 3959840787)) (node (lf 1827035) (lf 1153025970560024632) (lf 1827035) (lf 1827035)) (lf 3227925)) (node (node (lf 1543675923) (lf 8043708257722201391158) (lf 1543675923) (lf 1543675923)) (node (lf 175926021652528) (lf 1022413883576811558) (lf 175926021652528) (lf 175926021652528)) (lf 132506789388457) (lf 3424597)) (node (node (lf 14832328845) (lf 125352647884858) (lf 14832328845) (lf 14832328845)) (node (lf 13893214411) (lf 1153025967607234572) (lf 13893214411) (lf 13893214411)) (lf 62129454063665) (lf 3539327)) (node (node (lf 1035927981128999046) (lf 119854821228628) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1080978823360118928) (lf 1153025968546758682) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 66528440295513) (lf 1080977169327194190))) (node (node (node (lf 1006739467) (lf 112158239719468) (lf 1006739467) (lf 1006739467)) (node (lf 1098979476094877844) (lf 1022405086275698708) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 843875) (lf 7969930296323065118788) (lf 843875) (lf 843875)) (lf 3162407)) (node (node (lf 1237015) (lf 981884782378696758) (lf 1237015) (lf 1237015)) (node (lf 55531042086981) (lf 1022431476971077688) (lf 55531042086981) (lf 55531042086981)) (lf 614443) (lf 3375461)) (node (node (lf 12819112087) (lf 9371873843126332932172) (lf 12819112087) (lf 12819112087)) (node (lf 114912724033677) (lf 1153025967741452302) (lf 114912724033677) (lf 114912724033677)) (lf 9445818464107209818288) (lf 100064618299446)) (node (node (lf 15637749927) (lf 139646433427540) (lf 15637749927) (lf 15637749927)) (node (lf 14564352199) (lf 990893083829141536) (lf 14564352199) (lf 14564352199)) (lf 208915598884972) (lf 8926494804))))) (node (node (node (node (node (lf 548869) (lf 139647037456468) (lf 548869) (lf 548869)) (node (lf 15637815465) (lf 1026940570130219098) (lf 15637815465) (lf 15637815465)) (node (lf 14564253847) (lf 8560172043696106668064) (lf 14564253847) (lf 14564253847)) (lf 14093884496544902398014)) (node (node (lf 9597722763) (lf 119852807913516) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855654) (lf 1022435872601735188) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1859779) (lf 140752253911108) (lf 1859779) (lf 1859779)) (lf 3359023)) (node (node (lf 1253527) (lf 1026920778920919094) (lf 1253527) (lf 1253527)) (node (lf 918844288368394372) (lf 1022431477373730878) (lf 918844288368394372) (lf 918844288368394372)) (lf 1941707) (lf 3359079)) (node (node (lf 10403111055) (lf 112158508220492) (lf 10403111055) (lf 10403111055)) (node (lf 8707800064226900869260) (lf 999920073085534222) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 958547) (lf 1035927978779656246))) (node (node (node (lf 1335435) (lf 1144039658134208519) (lf 1335435) (lf 1335435)) (node (lf 4228259855) (lf 125352648048740) (lf 4228259855) (lf 4228259855)) (node (lf 8120901717) (lf 140752253648932) (lf 8120901717) (lf 8120901717)) (lf 3195139)) (node (node (lf 13758505101) (lf 126452159529004) (lf 13758505101) (lf 13758505101)) (node (lf 8120639529) (lf 1022424877887946778) (lf 8120639529) (lf 8120639529)) (node (lf 108203214782563847118798886) (lf 1153043564893814872) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408193)) (node (node (lf 12416393367) (lf 1080976068271767610) (lf 12416393367) (lf 12416393367)) (node (lf 4899528773) (lf 124809335406672) (lf 4899528773) (lf 4899528773)) (lf 8389501029) (lf 3506545)) (node (node (lf 1318945) (lf 112158508515404) (lf 1318945) (lf 1318945)) (node (lf 113813078204559) (lf 1153035863748902932) (lf 113813078204559) (lf 113813078204559)) (lf 2023603) (lf 125353251864634))) (node (node (node (lf 319495) (lf 8926494840) (lf 319495) (lf 319495)) (node (lf 7583703085) (lf 1022405085738827788) (lf 7583703085) (lf 7583703085)) (node (lf 9224362949183415074970) (lf 1153029268558086192) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244301)) (node (node (lf 5436088337) (lf 1144014369366425654) (lf 5436088337) (lf 5436088337)) (node (lf 1040447) (lf 1022439171941974048) (lf 1040447) (lf 1040447)) (lf 62129454227529) (lf 3457357)) (node (node (lf 1794203) (lf 8053751866) (lf 1794203) (lf 1794203)) (node (lf 15638012101) (lf 6051198665889813790732) (lf 15638012101) (lf 15638012101)) (lf 909415) (lf 3416479)) (node (node (lf 1026913085091496068) (lf 1035941172315209806) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436448785) (lf 1153035863883120662) (lf 5436448785) (lf 5436448785)) (lf 8121147495) (lf 112159246712908))) (node (node (node (lf 1187973) (lf 100063880069164) (lf 1187973) (lf 1187973)) (node (lf 12282388627) (lf 1022407284896333838) (lf 12282388627) (lf 12282388627)) (node (lf 1827023) (lf 1153043562746331192) (lf 1827023) (lf 1827023)) (lf 3211543)) (node (node (lf 10134659219) (lf 9371873831031705026614) (lf 10134659219) (lf 10134659219)) (node (lf 4765294659) (lf 1022435873809694758) (lf 4765294659) (lf 4765294659)) (lf 1080992019110232232) (lf 3391835)) (node (node (lf 1319053) (lf 1144040757645852730) (lf 1319053) (lf 1319053)) (node (lf 14698537163) (lf 140752253452300) (lf 14698537163) (lf 14698537163)) (lf 132507192074417) (lf 8926167084)) (node (node (lf 3825541159) (lf 125352379449428) (lf 3825541159) (lf 3825541159)) (node (lf 5704933395) (lf 8191327230915257237530) (lf 5704933395) (lf 5704933395)) (lf 13872496543862660726840) (lf 1144027563506122757)))) (node (node (node (node (lf 155659) (lf 119855828140122) (lf 155659) (lf 155659)) (node (lf 3959791659) (lf 1035947769384976474) (lf 3959791659) (lf 3959791659)) (node (lf 14161600663) (lf 1153030366995988512) (lf 14161600663) (lf 14161600663)) (lf 141304358756543)) (node (node (lf 10403045515) (lf 8322187308) (lf 10403045515) (lf 10403045515)) (node (lf 135802505339063) (lf 140754333892628) (lf 135802505339063) (lf 135802505339063)) (node (lf 107598678076773038304280644) (lf 140752253927494) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359031)) (node (node (lf 1253401) (lf 1035927978175676470) (lf 1253401) (lf 1253401)) (node (lf 1026932878649892996) (lf 1022431477776384068) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1958091) (lf 3309929)) (node (node (lf 14966546575) (lf 981896877006602316) (lf 14966546575) (lf 14966546575)) (node (lf 1695823) (lf 1153003977911222292) (lf 1695823) (lf 1695823)) (lf 974899) (lf 1080963975187660854))) (node (node (node (lf 1089541) (lf 126452763689062) (lf 1089541) (lf 1089541)) (node (lf 7449403407) (lf 1080990362728530022) (lf 7449403407) (lf 7449403407)) (node (lf 1794139) (lf 8560118003799113007142) (lf 1794139) (lf 1794139)) (lf 3482023)) (node (node (lf 13892722831) (lf 1144046255204073516) (lf 13892722831) (lf 13892722831)) (node (lf 12416639129) (lf 140752723329050) (lf 12416639129) (lf 12416639129)) (node (lf 9076870068535266394278) (lf 1153049062854688862) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178821)) (node (node (lf 12416458905) (lf 113255335444538) (lf 12416458905) (lf 12416458905)) (node (lf 5436416069) (lf 140752723771472) (lf 5436416069) (lf 5436416069)) (lf 8389500973) (lf 3252619)) (node (node (lf 1319057) (lf 1080977167783460942) (lf 1319057) (lf 1319057)) (node (lf 8781587041621250719886) (lf 1153049057888632852) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1728691) (lf 126452897726522))) (node (node (node (lf 1368199) (lf 139646433427463) (lf 1368199) (lf 1368199)) (node (lf 131953274978448) (lf 1022424876948422668) (lf 131953274978448) (lf 131953274978448)) (node (lf 1826911) (lf 1153035865627951152) (lf 1826911) (lf 1826911)) (lf 3162383)) (node (node (lf 14026940559) (lf 8412634131997808754742) (lf 14026940559) (lf 14026940559)) (node (lf 8523341879) (lf 1022408385884373028) (lf 8523341879) (lf 8523341879)) (lf 108807751488355205487591464) (lf 3178833)) (node (node (lf 10805797005) (lf 1035947767908483130) (lf 10805797005) (lf 10805797005)) (node (lf 1663051) (lf 7674566187574735667212) (lf 1663051) (lf 1663051)) (lf 16175194343) (lf 3539325)) (node (node (lf 88859811120682653817520134) (lf 9372026966613175435342) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912858316945) (lf 140752253534230) (lf 114912858316945) (lf 114912858316945)) (lf 7986798647) (lf 112159246745676))) (node (node (node (lf 1253521) (lf 119852807700524) (lf 1253521) (lf 1253521)) (node (lf 1515669) (lf 1022424877082640398) (lf 1515669) (lf 1515669)) (node (lf 6376071201) (lf 990906279982137406) (lf 6376071201) (lf 6376071201)) (lf 3162395)) (node (node (lf 1220629) (lf 1080963973643927606) (lf 1220629) (lf 1220629)) (node (lf 14161584323) (lf 1022424879364341808) (lf 14161584323) (lf 14161584323)) (lf 893003) (lf 3539291)) (node (node (lf 14832279693) (lf 8322482234) (lf 14832279693) (lf 14832279693)) (node (lf 1679437) (lf 1153003977508569102) (lf 1679437) (lf 1679437)) (lf 141303419314385) (lf 131948911886343)) (node (node (lf 7046766629) (lf 126451891093588) (lf 7046766629) (lf 7046766629)) (node (lf 48933972254741) (lf 1153049058291286042) (lf 48933972254741) (lf 48933972254741)) (lf 1007707) (lf 119852807913479)))) (node (node (node (node (lf 1138821) (lf 125352379449351) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 9372026973210245202010) (lf 24741897609229) (lf 24741897609229)) (node (lf 16577519767) (lf 1153040262600785952) (lf 16577519767) (lf 16577519767)) (lf 9445881521099197104318)) (node (node (lf 7453250302387237781643) (lf 119854821228588) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010591510958326464662) (lf 1022431474689376278) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003074085041039229124) (lf 1153040265822011472) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359035)) (node (node (lf 5972893719) (lf 100063880609846) (lf 5972893719) (lf 5972893719)) (node (lf 12027736542807803314182) (lf 140752723673156) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 2056395) (lf 3457387)) (node (node (lf 14966841495) (lf 1026932873280389196) (lf 14966841495) (lf 14966841495)) (node (lf 61029271347279) (lf 6789194534027151147028) (lf 61029271347279) (lf 61029271347279)) (lf 111830139851395718072385586) (lf 100064618840118))) (node (node (node (lf 565253) (lf 1144040758250029158) (lf 565253) (lf 565253)) (node (lf 11142328850567661928462) (lf 1144040757646032998) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 12765696389844703002650) (lf 1153035864956862502) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3178761)) (node (node (lf 1140973581) (lf 918834384642457654) (lf 1140973581) (lf 1140973581)) (node (lf 11585104751532957843482) (lf 1022413883174158368) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1908841) (lf 3342661)) (node (node (lf 50031738707987) (lf 1080977167783411770) (lf 50031738707987) (lf 50031738707987)) (node (lf 7047094345) (lf 140752723837016) (lf 7047094345) (lf 7047094345)) (lf 15906676941) (lf 3449251)) (node (node (lf 11476983971) (lf 981897976518230094) (lf 11476983971) (lf 11476983971)) (node (lf 1712209) (lf 1153009475603660822) (lf 1712209) (lf 1712209)) (lf 8121131109) (lf 9060679738))) (node (node (node (lf 204817) (lf 100059450884140) (lf 204817) (lf 204817)) (node (lf 1466419) (lf 124809334849548) (lf 1466419) (lf 1466419)) (node (lf 69825364451407) (lf 140752253747248) (lf 69825364451407) (lf 69825364451407)) (lf 3326223)) (node (node (lf 14027071633) (lf 918834387863830582) (lf 14027071633) (lf 14027071633)) (node (lf 4228325409) (lf 124809335046180) (lf 4228325409) (lf 4228325409)) (lf 132506789404873) (lf 3342673)) (node (node (lf 1269909) (lf 1144034160575987770) (lf 1269909) (lf 1269909)) (node (lf 6107553867) (lf 7305739392490930634764) (lf 6107553867) (lf 6107553867)) (lf 16040911055) (lf 3441023)) (node (node (lf 819747502366670982) (lf 1026940568519524436) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 132505178579089) (lf 1153009475872096282) (lf 132505178579089) (lf 132505178579089)) (lf 2023655) (lf 1144026464598868044))) (node (node (node (lf 1646745) (lf 8321974316) (lf 1646745) (lf 1646745)) (node (lf 1351829) (lf 1044959917650018318) (lf 1351829) (lf 1351829)) (node (lf 193520355442720) (lf 1153043563148984382) (lf 193520355442720) (lf 193520355442720)) (lf 3195173)) (node (node (lf 1243039678253408260) (lf 8412697182392592056374) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 46734412161093) (lf 140752723509296) (lf 46734412161093) (lf 46734412161093)) (lf 909355) (lf 3473761)) (node (node (lf 10805797007) (lf 8486430127586663841868) (lf 10805797007) (lf 10805797007)) (node (lf 12249124496039062568972) (lf 1153012773601722382) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 9445818464107210014928) (lf 139646432804869)) (node (node (lf 11342766245) (lf 131949717749844) (lf 11342766245) (lf 11342766245)) (node (lf 12544308434414017740820) (lf 990888685782564896) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1711436586065756268) (lf 131950321729620)))) (node (node (node (node (lf 1138823) (lf 125352647884807) (lf 1138823) (lf 1138823)) (node (lf 11068532857727317475340) (lf 1035953266943115364) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1108004269683425430) (lf 1153049058693939232) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 17249059056)) (node (node (lf 9887797105876965343236) (lf 125352647884844) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9076653869361651826838) (lf 1022407285701640218) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003074083391570215076) (lf 1153043564356943952) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506491)) (node (node (lf 3825475609) (lf 112155823800378) (lf 3825475609) (lf 3825475609)) (node (lf 15503777987) (lf 1022439174492110918) (lf 15503777987) (lf 15503777987)) (lf 1941613) (lf 3408241)) (node (node (lf 999903581619568790) (lf 9371981929517390020684) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 122609573945547) (lf 7010591491709087449108) (lf 122609573945547) (lf 122609573945547)) (lf 2007251) (lf 113258623778874))) (node (node (node (lf 1613957) (lf 131950456045680) (lf 1613957) (lf 1613957)) (node (lf 401449) (lf 139646433460344) (lf 401449) (lf 401449)) (node (lf 122610379350171) (lf 8560118009296671146032) (lf 122610379350171) (lf 122610379350171)) (lf 3293449)) (node (node (lf 2214731789) (lf 1026920777309962294) (lf 2214731789) (lf 2214731789)) (node (lf 516155) (lf 1022425977802244128) (lf 516155) (lf 516155)) (lf 66528037642343) (lf 3260743)) (node (node (lf 1270064576834265106) (lf 119852807913530) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 14564270279) (lf 17181925596) (lf 14564270279) (lf 14564270279)) (lf 7584211023) (lf 3187075)) (node (node (lf 10773096719422698307588) (lf 1026933972792016974) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7583965263) (lf 1153025968278323222) (lf 7583965263) (lf 7583965263)) (lf 7852564565) (lf 112159112200268))) (node (node (node (lf 1187975) (lf 981884780365135916) (lf 1187975) (lf 1187975)) (node (lf 1499315) (lf 140754333827084) (lf 1499315) (lf 1499315)) (node (lf 140202699612367) (lf 1153029269094957112) (lf 140202699612367) (lf 140202699612367)) (lf 3277077)) (node (node (lf 1812111379) (lf 8412643139197063512118) (lf 1812111379) (lf 1812111379)) (node (lf 175926021652512) (lf 1022421580158320678) (lf 175926021652512) (lf 175926021652512)) (lf 1080992019110461640) (lf 3473749)) (node (node (lf 1810587) (lf 1144039658134208570) (lf 1810587) (lf 1810587)) (node (lf 13758980291) (lf 7969876222341210996748) (lf 13758980291) (lf 13758980291)) (lf 13577312605488510992464) (lf 8925839367)) (node (node (lf 1035927981061849222) (lf 119855089664084) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1080978823360086160) (lf 1153029267081691162) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 66527500640313) (lf 113258758340686))) (node (node (node (lf 1812045835) (lf 112158508154924) (lf 1812045835) (lf 1812045835)) (node (lf 1499191) (lf 1022413882368851988) (lf 1499191) (lf 1499191)) (node (lf 811075) (lf 1153035866970128452) (lf 811075) (lf 811075)) (lf 3375405)) (node (node (lf 10256632912558071889926) (lf 981884782647132214) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 97926090784102505085681668) (lf 1022435875017654328) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 109412288176133264657432618) (lf 3391845)) (node (node (lf 14966595735) (lf 1026932871938080844) (lf 14966595735) (lf 14966595735)) (node (lf 121510062301325) (lf 1153029266276384782) (lf 121510062301325) (lf 121510062301325)) (lf 9445818464106941382832) (lf 918834388602028086)) (node (node (lf 11879653541) (lf 139646433460308) (lf 11879653541) (lf 11879653541)) (node (lf 14564352151) (lf 1153022670414479392) (lf 14564352151) (lf 14564352151)) (lf 1711436586065756268) (lf 9060712532))))) (node (node (node (node (node (lf 90119) (lf 1080983766396960858) (lf 90119) (lf 90119)) (node (lf 15637881001) (lf 9371972930014716657754) (lf 15637881001) (lf 15637881001)) (node (lf 16577667223) (lf 1153029267484344352) (lf 16577667223) (lf 16577667223)) (lf 14093884496544365527102)) (node (node (lf 10403029131) (lf 125351037141036) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407855638) (lf 124809334915092) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1859747) (lf 1153043563551637572) (lf 1859747) (lf 1859747)) (lf 3408175)) (node (node (lf 12282175639) (lf 9371972910223507357750) (lf 12282175639) (lf 12282175639)) (node (lf 8412634141899923931268) (lf 140750239850558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1941675) (lf 3424615)) (node (node (lf 12819062935) (lf 1144026463994544204) (lf 12819062935) (lf 12819062935)) (node (lf 8707854109071898132620) (lf 140752253468686) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 958515) (lf 1035927976698888199))) (node (node (node (lf 1597579) (lf 1144039658738401380) (lf 1597579) (lf 1597579)) (node (lf 2886000655) (lf 1144039658134372452) (lf 2886000655) (lf 2886000655)) (node (lf 8120901657) (lf 6789194543922755797030) (lf 8120901657) (lf 8120901657)) (lf 3260675)) (node (node (lf 918813498284261508) (lf 1144040757645852716) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8120639513) (lf 1022431474957811738) (lf 8120639513) (lf 8120639513)) (node (lf 108203214782563297027211302) (lf 1153049062452035672) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440961)) (node (node (lf 14563877015) (lf 112158239719482) (lf 14563877015) (lf 14563877015)) (node (lf 5436416071) (lf 999913473130086480) (lf 5436416071) (lf 5436416071)) (lf 7315693645) (lf 3359091)) (node (node (lf 270361) (lf 1144026463994839116) (lf 270361) (lf 270361)) (node (lf 131405532684431) (lf 1153040261795479572) (lf 131405532684431) (lf 131405532684431)) (lf 2056419) (lf 126450682773509))) (node (node (node (lf 581639) (lf 8322482183) (lf 581639) (lf 581639)) (node (lf 7583703081) (lf 1022407284762116108) (lf 7583703081) (lf 7583703081)) (node (lf 9224371956382669815962) (lf 1153030368069730352) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260685)) (node (node (lf 5436219409) (lf 7600977392753112088630) (lf 5436219409) (lf 5436219409)) (node (lf 4228341815) (lf 1044959918857977888) (lf 4228341815) (lf 4228341815)) (lf 66527500738633) (lf 3490125)) (node (node (lf 14698111123) (lf 8322187322) (lf 14698111123) (lf 14698111123)) (node (lf 14564335817) (lf 1153002877862707212) (lf 14564335817) (lf 14564335817)) (lf 8523735119) (lf 3441021)) (node (node (lf 1368103) (lf 9371981930616901648462) (lf 1368103) (lf 1368103)) (node (lf 7583965201) (lf 8191327228716233981974) (lf 7583965201) (lf 7583965201)) (lf 8121147447) (lf 112158508154885))) (node (node (node (lf 1253509) (lf 1144014369366392876) (lf 1253509) (lf 1253509)) (node (lf 1466533) (lf 1022408384407977998) (lf 1466533) (lf 1466533)) (node (lf 2089183) (lf 1153049060304551992) (lf 2089183) (lf 2089183)) (lf 3227927)) (node (node (lf 10403094675) (lf 981884780365381686) (lf 10403094675) (lf 10403094675)) (node (lf 5033730115) (lf 124809335062566) (lf 5033730115) (lf 5033730115)) (lf 1080992018976014504) (lf 3440987)) (node (node (lf 14832377997) (lf 131949449314362) (lf 14832377997) (lf 14832377997)) (node (lf 13893197963) (lf 1153043559793541132) (lf 13893197963) (lf 13893197963)) (lf 141303419363537) (lf 125353251864620)) (node (node (lf 7046766631) (lf 125352647884884) (lf 7046766631) (lf 7046766631)) (node (lf 1794259) (lf 1153040262198132762) (lf 1794259) (lf 1794259)) (lf 13872496542763149099064) (lf 1144027563506122759)))) (node (node (node (node (lf 548875) (lf 1144034160575987719) (lf 548875) (lf 548875)) (node (lf 483371) (lf 9371981937213971415130) (lf 483371) (lf 483371)) (node (lf 16577716423) (lf 990906277968871456) (lf 16577716423) (lf 16577716423)) (lf 9445881521099734106334)) (node (node (lf 11476787339) (lf 139646433132588) (lf 11476787339) (lf 11476787339)) (node (lf 101717107859607) (lf 1022405086409916438) (lf 101717107859607) (lf 101717107859607)) (node (lf 107598678076773038304280612) (lf 1153043563685855302) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408183)) (node (node (lf 1677910037) (lf 9371981917422762115126) (lf 1677910037) (lf 1677910037)) (node (lf 1630279) (lf 1022435875822960708) (lf 1630279) (lf 1630279)) (lf 1958059) (lf 3359083)) (node (node (lf 14966841499) (lf 981896877275037772) (lf 14966841499) (lf 14966841499)) (node (lf 44535523139599) (lf 1153006176934510612) (lf 44535523139599) (lf 44535523139599)) (lf 811091) (lf 100063880069125))) (node (node (node (lf 106501) (lf 126452897906790) (lf 106501) (lf 106501)) (node (lf 11142112670088564097038) (lf 9372026979807314968678) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 52232909905947) (lf 1153025969352065062) (lf 52232909905947) (lf 52232909905947)) (lf 3514795)) (node (node (lf 13892706443) (lf 8322482220) (lf 13892706443) (lf 13892706443)) (node (lf 101717040758936) (lf 140754333941786) (lf 101717040758936) (lf 101717040758936)) (lf 8781695141208057757862) (lf 3195205)) (node (node (lf 14563942553) (lf 981897974504865850) (lf 14563942553) (lf 14563942553)) (node (lf 5973286981) (lf 124809335472216) (lf 5973286981) (lf 5973286981)) (lf 7315497005) (lf 3375481)) (node (node (lf 2617548835) (lf 113257751412814) (lf 2617548835) (lf 2617548835)) (node (lf 8781650092566125297806) (lf 1153006177068728342) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9224480056518695862450) (lf 131950321729594))) (node (node (node (lf 1630343) (lf 139647037456504) (lf 1630343) (lf 1630343)) (node (lf 16107577488) (lf 1022425976460066828) (lf 16107577488) (lf 16107577488)) (node (lf 6376087631) (lf 1153040263674527792) (lf 6376087631) (lf 6376087631)) (lf 3211535)) (node (node (lf 11879456909) (lf 8486421108292781178934) (lf 11879456909) (lf 11879456909)) (node (lf 17114325175) (lf 1022413883442593828) (lf 17114325175) (lf 17114325175)) (lf 108807751488355205353373736) (lf 3211601)) (node (node (lf 1319067) (lf 1080983764853276730) (lf 1319067) (lf 1319067)) (node (lf 5302231115) (lf 1153009474932572172) (lf 5302231115) (lf 5302231115)) (lf 17114734831) (lf 3359103)) (node (node (lf 100616656707747) (lf 113258020143182) (lf 100616656707747) (lf 100616656707747)) (node (lf 132505178595529) (lf 1153043560464629782) (lf 132505178595529) (lf 132505178595529)) (lf 17114783975) (lf 1144026463994478597))) (node (node (node (lf 1384593) (lf 125351036928044) (lf 1384593) (lf 1384593)) (node (lf 2007225) (lf 1022425976594284558) (lf 2007225) (lf 2007225)) (node (lf 6376005665) (lf 1153035866567475262) (lf 6376005665) (lf 6376005665)) (lf 3195163)) (node (node (lf 1243006692703223812) (lf 100063611879478) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 8338874188302428700867) (lf 1022431476434206768) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 892971) (lf 3318163)) (node (node (lf 1810581) (lf 139646433427514) (lf 1810581) (lf 1810581)) (node (lf 44535388872717) (lf 1153006176531857422) (lf 44535388872717) (lf 44535388872717)) (lf 141303419314353) (lf 131950455947308)) (node (node (lf 3825606697) (lf 126452159529044) (lf 3825606697) (lf 3825606697)) (node (lf 12544308436063486623812) (lf 990883188224344096) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1007675) (lf 119855827861588)))) (node (node (node (node (lf 1204357) (lf 125353386246244) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 119855089909850) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108007568621060294) (lf 999920074293493792) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 9408965512754617893054)) (node (node (lf 1155085) (lf 119855089664044) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925158) (lf 124809334931478) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003074085041039229092) (lf 999920077514719312) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391803)) (node (node (lf 2214797333) (lf 1144014369366933558) (lf 2214797333) (lf 2214797333)) (node (lf 13893181639) (lf 1022431477910601798) (lf 13893181639) (lf 13893181639)) (lf 2056363) (lf 3506539)) (node (node (lf 14966841487) (lf 9371972922318135263308) (lf 14966841487) (lf 14966841487)) (node (lf 52232238784527) (lf 7010555462912068419604) (lf 52232238784527) (lf 52232238784527)) (lf 2023669) (lf 1144014369836744758))) (node (node (node (lf 1155205) (lf 131950321795184) (lf 1155205) (lf 1155205)) (node (lf 11142328850567259275278) (lf 131949717815408) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 12765696389844702937114) (lf 140752253665318) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3211529)) (node (node (lf 2214731791) (lf 927841584031416374) (lf 2214731791) (lf 2214731791)) (node (lf 94905178124557991190806554) (lf 1022418281220735008) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 62129454243941) (lf 3162439)) (node (node (lf 50031738707979) (lf 113257751363642) (lf 50031738707979) (lf 50031738707979)) (node (lf 7047159881) (lf 124809469722718) (lf 7047159881) (lf 7047159881)) (lf 1957999) (lf 3473785)) (node (node (lf 12013854883) (lf 981897976786665550) (lf 12013854883) (lf 12013854883)) (node (lf 5436465229) (lf 8191147084731138834454) (lf 5436465229) (lf 5436465229)) (lf 8121131093) (lf 8926494778))) (node (node (node (lf 598033) (lf 918834384642424876) (lf 598033) (lf 598033)) (node (lf 3959873587) (lf 1022439170599796748) (lf 3959873587) (lf 3959873587)) (node (lf 14967070927) (lf 1153043562209460272) (lf 14967070927) (lf 14967070927)) (lf 3178773)) (node (node (lf 14027202705) (lf 9371864823832450269238) (lf 14027202705) (lf 14027202705)) (node (lf 4228259873) (lf 1044959919126413348) (lf 4228259873) (lf 4228259873)) (lf 132506789404841) (lf 3375445)) (node (node (lf 14832328853) (lf 1080989262411497530) (lf 14832328853) (lf 14832328853)) (node (lf 6107521091) (lf 8560117989505461846028) (lf 6107521091) (lf 6107521091)) (lf 17114718415) (lf 3473791)) (node (node (lf 1035920284480454790) (lf 1035947767908483156) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1080978823360118984) (lf 1153018271965249562) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16577781943) (lf 1035941173053407310))) (node (node (node (lf 1646761) (lf 139646432919596) (lf 1646761) (lf 1646761)) (node (lf 2007189) (lf 140752723230734) (lf 2007189) (lf 2007189)) (node (lf 193519952724000) (lf 1153049060707205182) (lf 193519952724000) (lf 193519952724000)) (lf 3227941)) (node (node (lf 1220755) (lf 8486484158687564480566) (lf 1220755) (lf 1220755)) (node (lf 55530505183301) (lf 140754334122032) (lf 55530505183301) (lf 55530505183301)) (lf 811083) (lf 3490145)) (node (node (lf 12819112091) (lf 927853681478058060) (lf 12819112091) (lf 12819112091)) (node (lf 121510062301387) (lf 1153018271159943182) (lf 121510062301387) (lf 121510062301387)) (lf 9445818464107210014896) (lf 139646903238700)) (node (node (lf 11879653543) (lf 1144046255204073556) (lf 11879653543) (lf 11879653543)) (node (lf 12544308436063486509076) (lf 1153018272367902752) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 1711436586065756268) (lf 8053751815)))) (node (node (node (node (lf 1204359) (lf 125353386279012) (lf 1204359) (lf 1204359)) (node (lf 3288686607) (lf 9371981942711529554020) (lf 3288686607) (lf 3288686607)) (node (lf 1108007568620961942) (lf 1153018272636338212) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 17249059056)) (node (node (lf 81000834017446539126980612) (lf 1144039658134208556) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653868811560468630) (lf 1022413882771505178) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892455) (lf 1153049061915164752) (lf 1892455) (lf 1892455)) (lf 3522875)) (node (node (lf 5972959257) (lf 981896874993221690) (lf 5972959257) (lf 5972959257)) (node (lf 15503843527) (lf 1044959921408114758) (lf 15503843527) (lf 15503843527)) (lf 7584194661) (lf 3441009)) (node (node (lf 999903581619568782) (lf 1080976068808933452) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 122609573945543) (lf 1153022669609173012) (lf 122609573945543) (lf 122609573945543)) (lf 2007219) (lf 8926167098))) (node (node (node (lf 1105927) (lf 1144046255673950320) (lf 1105927) (lf 1105927)) (node (lf 401425) (lf 1022398488668962828) (lf 401425) (lf 401425)) (node (lf 9224371956933029675210) (lf 1153022671488221232) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326217)) (node (node (lf 3288473613) (lf 1035927976698921014) (lf 3288473613) (lf 3288473613)) (node (lf 8523341883) (lf 1022431475360464928) (lf 8523341883) (lf 8523341883)) (lf 66527500755017) (lf 3342663)) (node (node (lf 1270064576834265098) (lf 125351037141050) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 15638012103) (lf 140752723886174) (lf 15638012103) (lf 15638012103)) (lf 925807) (lf 3219847)) (node (node (lf 10773348921001831055364) (lf 1026933973060452430) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436465169) (lf 1153029266813255702) (lf 5436465169) (lf 5436465169)) (lf 2007269) (lf 112155823800327))) (node (node (node (lf 1253511) (lf 1026920777309929516) (lf 1253511) (lf 1253511)) (node (lf 1466531) (lf 1022398488803180558) (lf 1466531) (lf 1466531)) (node (lf 14967070927) (lf 1153030368606601272) (lf 14967070927) (lf 14967070927)) (lf 3293461)) (node (node (lf 3422724115) (lf 8855364996966898057270) (lf 3422724115) (lf 3422724115)) (node (lf 175926021586976) (lf 1022424878693253158) (lf 175926021586976) (lf 175926021586976)) (lf 1080992019110461608) (lf 3490133)) (node (node (lf 10805747853) (lf 1080990361923141690) (lf 10805747853) (lf 10805747853)) (node (lf 14698520779) (lf 7969930265536739541004) (lf 14698520779) (lf 14698520779)) (lf 13577312605488510992432) (lf 8926461959)) (node (node (lf 1384489) (lf 1144034160575987796) (lf 1384489) (lf 1384489)) (node (lf 1080978823225868432) (lf 7969930273233320935450) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 13872496543863466164312) (lf 113258624155726))) (node (node (node (lf 5033271307) (lf 1144026463994478636) (lf 5033271307) (lf 5033271307)) (node (lf 34638441930775) (lf 1022418280415428628) (lf 34638441930775) (lf 34638441930775)) (node (lf 811043) (lf 990910678431367236) (lf 811043) (lf 811043)) (lf 3440941)) (node (node (lf 1252013892092182534) (lf 9371927874227233570870) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 97926681079912863791333380) (lf 124809335210040) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1958125) (lf 3424613)) (node (node (lf 12819112079) (lf 1035940071327039564) (lf 12819112079) (lf 12819112079)) (node (lf 121509793800333) (lf 1153030365788028942) (lf 121509793800333) (lf 121509793800333)) (lf 9445818463007429755056) (lf 927841584031383559)) (node (node (lf 12416524453) (lf 8486529214475047567450) (lf 12416524453) (lf 12416524453)) (node (lf 14967054535) (lf 1153025968949411872) (lf 14967054535) (lf 14967054535)) (lf 2089087) (lf 139646433132549))))))
set_option maxRecDepth 524288 in
private def p23017 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x137a0edc04d03b5071601d81c4888717cc22144478be6111a21fc5f3087d11162f9844485df121417740b1809202c2259c4830965029e01b80a6892f120424b449b8902126a258c483096112be24184ae895b120c25644ab890612aa183c03d060d0c1601e8304861700f41854309807a0c22186c03d061912662408498893b120424e4d9f8bd2367a6cec5e91b39350e2f98d429a3b013468e46238c46004a048c0910a3536a602c80ef0cb218da455c241047622aa6d3c241146d36962d780eb1b41368e1f483eb005536862898511012a344a252c5410949367e2f685ef12a536762f685eb1435366e027841887370d3c1db839a98cb319416c8c1a9b332dec1118c2e9b2f114c22889b69b2b0d9c05780949b2715441ad83ae9b2315441e5857a8d2b17a434a4d8f99621bea6c5c47b0a8a17346c54d8d841e36261658d889b17072c2524d898a9217de2f485f68bfb17a42fe4d878b72149468046818e461a0269fc355196d1a1669f868499f319b409c474f841e34122fcc5e90bf11c5e0e38239046117de2fb8cf90e9d1b2e39186ca8d2b1c5c34a4d858e9a18c416d4d83841a34126b7c23b1add360667b869a9aff1d443424d7d83c22ba26b4cd6900b135ee02c8d69014135e60328069049135de2a786109aeb15342564d7388ce34ba6b8cce50d4535be10582308dc71b8c3a886f108e51c0639187009adb150425146398e5a18e402c46d18da201626b5c5b90a4a11e413d81b9091e17dc37fc6ff0e6a1d1a331c73d0cc51ca63a287290b2918ee31d80588cb31cfc32c4d698c8618da6b3c0db01fd1a4639a86908e571cd439585948c9b1cf432646438e7e190a6b2c10b0535358e0978d6181a601e26afc6430e7e19926aec0430cca03fa31dc63b01e21c6432e46d18c721cb43684d5b8406092233bc72d0ced3566411882700f1355e0668078996732cc16d4d55826201e26a9c20d056917d665b85bb09da17d234fc69f0d561bb26a8c5f10b9e154c3084d4f8bde0b2437b4cdf99be1b8a6a6c6ab0d3d1c2639187089a9708ec119474f8e9e1a54301c5eb0c0616341584d498de611d26a3cce50e8134162f782bb1a091b0e36187450de51b263a886c89a8b17242a086009a8714442d484449a8312dc2af4d3f8ea21a8a69ec3cb075934ee11d82de9a730d1403c466d8e7a19b267accf500b134de1a580788d271bbc3494d358952138a699c5330ae934c629d86008e2b1c5427e4d2f8a9e183a3a1c5d10c1d18ae31587429a1b17b41a9852b1a1934b63a886e28c0f17ac3034d2b8a8e181a694c5e90a5a08ec2fd82df1a4f1d0c3a286a48def172c302462f8c5e1bda692c0ad0491093e10282488497093c037824a883f1764085829e8833107c2d184189a4717ac2fa8d091a4317ac2e485410c05129e23d84a68e1f120c2aa831f0baa12ca319c6330e1e13f2388c4fd04621c443a286869a3f13f43a087510e1d3476241848703ad1bae31786ea9a3711542f58d190bea1d0431986e30e9e334a68cc45506aa151c2f585810b0a18041ed84328dcb1d143724d1786d60da401543db87b61b9268ac2450abd1a2e34587549a271214243802a9a230f9c22d844699af17ac66b46c58e461b12687c7430e8a1c72686c7530c561b943a786330e8217d42c284329a1717ac3014d078bb2341a684ccf90e9d341e08582988e0f16b421046098bd61822345c7350e0d18b610782308c13082c16286090eae18b4345823b0461341612b82b0843f13bc27d8561043e0e6a15bc20f04ae0ada681c5211a0317a42fa4cff868610aa67ec3e70bb2116c08584208c0317ac3004cfb8dc633e63a8874099ef1c8c34542378bd6083c16582370c121a2c391875683ab01340ea4cf58e3218ea09fc2e9064104f609f800d027933ce12e829899e30fe420085ae981700e40948078980b06c40e24c019802302c1928c0498030cac1988c0099df06d41094001801e00041f682fc99db01340fc8078881f0d7c28d4409881e10242d74ceb809e0cfc03c4ce9983a156c6084ce78ade0abc03a84e48ceb1cfc33a46b78e7a1ada38bc6330bfb1d042fe44eb89d617f43a086330d2a1c9c15884f90b2913ae27584ef0b2a0ac439587350d31052636384fd0c5e1c5a0a3c147029200aa65dc3e70be632ec2238369064133963a8869499c717ac12b85cb056e33143014ce199a211ca66fc7510de10f6e315875287af0f5c03883da99bb0edc1a7837299b717ac1658549041e181c66282b4938717cc2248cda914322844e18a2c99b7051422d844187ce110224ac48109293356333872d0ca1333e0dc82390431282611c821a938714b451789c30c661d042f58ccf0bed270e51786e30e9e335466d845108a628244e185f3028a32ea66dca2f19b317ac2a48cd7858a181a66ac44d08b6282466984651385334e2f5854706aa18042c584328d5317cc65d46318c621aa2668ccb10de1333e2dd89ea999b17ec27782b099970c0c0154cc98be60f9c22b8365087d331e2f983e708ae0d942234cc58ea61a5e3a2869699870edc2394cc18bd61b8c37286330c561d043a985f509d2180265fc4b50bc132f621285e299770d941f38446997316cc29585f6996f17b41f18432996b08ec2a482c505b6180c659c6a319631d443a74caf8a5a17ea26fc5d30c2d137626e807709bd) (q (ReplayFast.packedGroup 6 0x222e01e8d38802333d402c86690d5e03f400883108c170214053428d9c8a15441e5853306b611941d483af051a15e4103888b0a36379410484b50c1638bc72482b9059e0a8472589611462228c48587051a8e360a725ce4b0b6617e43a387410daa33942f0858d0b8e0ac445f4e4b92c624344f78d050b8e16dc7254e4f8daa17826f2c55107960d6c2328de49c9737a42f04e3b89d2342a719c58d05610a362a883cb06b611941d783a90a66032c722828d1c760b42146c55107960d6c1d780cb075214cc1468e329c8b17c430d4e3f81c203f2716c0810155222e2a883cb0b420d6c716468586662caa305c3cb06b6154430583ad032e0ea2267c6370cf6133a305c49f06b614cc1e585511c7e15e425a8207067e138c2408465075e392c2f8860b0a36393404785bf041202a4027830f06b638bc15c82a1083639141f0888b0366171424e82f10d0a16cc2f087370e621c2431584a309d23402342c6850b8a16dc2f087310db210941f746858d0a2232726c28b024a0aba445c20901520ae415083e1059e1a1445788731116218c12b85bb0b9a13aa342c545047608cc34282da9c970f2c2a885331c7e15e41ad820708ca0ebc7178e4985a202b41568cea9c8f15142514e459b46106a721c5c91a421a2c3894e3f87960d6c2a88e3f01960ebc720c60d0c3538fe29983cb0aa238ec30d4e3d841e08ca71dc5f10c1a182c7194e3980ea0aba719c203009e0d6c717831700f2049420d859d0b5a16a47194e378daa1d5271ac1af037938ce20483af1c63032c1244e2f807a00dc1c24e2d8b5211941d78191083538ae2aa81d3096538a632c86649c4f07b467a4e258b6617e2711c5bb1b59381e2938e069c43191c32e4e1f80da094270ec35306e910a667a84288dc3170c30244298dc210a270dc52b0bf538662c584f30865385e3ac874b0c0e181427485811a01385649a83b71249384e2e18e029c2315542ea831f0955383e2a486069c1b16ec2fc4e0b8b8a1caa704c0bd014110d61f184349c0f0bec2484e058546178a701cd011a121812700c5551bc937fe2df84949bfb13dc2194dfb810a00aa3a8c54b0ea137e636a85e29bef16cc2dd89f29beb18e43284df380ee01cc2154df184760b6a21bccfb086d37be09682ae9bdb01b41ef4deb8b7635cc67d873e9bd31b5434c444586be112422246d18da20f226f3c5c30b6633026edc3e31bb5379618f83a89bc7173c2a9860e9983330421984ed09e637866808ddf9a1218026edc5bb1b56330421987531bb5377665884331bb713cc3004dd98dd610d26ebc4b51bab108c2ef4dd38c6e374633d84ca9b9f34246804dcd8dbe1d2a159cd47056530366088c0d07262dc26e5c1fb03a937261f68baa9b8f16ec6b94dc585fa370e35080589b830edc17d8c7c8df31be43974ce385f6338a6dfc62b0e6136f6098842a9b7716d425c85e09a9336ac6a44db98daa1b9a6dbc5b3084a36ac39885e29b6b319462b4db3897232d62938cb499c7338c39f4db18ea61b9439f4daf99f634026d6c52d1a01321617d8c849b571b9431585f49b2703f4331862699bf337c23a4d7b891a0fbc36f87029ae714ac6804d6d99f617e26b5c5570e85359e21284729aa708142704ce786aa10ca671c3ef19a71ad43734ccd8b6e32ee21285de996b0bec2464caf8aae183a3a8c20b0ddd0eae28683aa844f089c37747458972177a39fc353196d1cf60178d7a8e6b17a46b5421f8a96087a275c5e909d51cce2f48ccc8beb17a42fa472d8bd632d2304c5490c1108de2a482368e4f080c6734723809e32ea390c45519a51c661648ce2894b11ec25247158086359a389c47b1ad91c362f88d728e1717bc6a947058bd232ba15bc2c7056d1bde2f586f680030cbc00042b58bde0ad2246c479091903be01880ee894711ec25141bf806606fa0dec03303790bfe01a82fe85fb00d417e4301806a0c0204fc02f013d026e017809a813b00bc04e40a1805e028207fc04301fd040e02181028203010c08040fd808603f2055c0410155073602281cc81eb00c407a40f3806203ca078c03101e10c4e0238312862b011c18a4311808e0c42302c5eb0c091b663a286d88dfb1d1437e45958ea2165237cc7510e091a363a8868c80271c6400946b38e321aca323c7190c8d1b4e38c870a8ca71c6432946bd8e321b4a35dc7190d791ac639686b08ccf1cb4333465b8e5a196a355c72d0d751a0e35586828dbf1be436f46c78df21b1a377c7230e291b6e39187208dab1cd439946b58e6a1b6a350c6a10d691afe35086d48d5f1a8435f467b8dde1c3233cc6ef0cf1189639f86248cdf1cfc357463f8e7e19ba311c73d0c4518f639e867a8b2b1c9c2ca44fd8e2613f202cc63f00b118de31e80588c6b18dc02c46278c6a0162009c627002518a631480128c4b18940094d2b8bd634aa158c5ef05610ace2f782b28bf717a42fd4cb98bd232e221bc5ed086d10ce2f68432886b17b421a44398bda10e2247c479091d124623c84909aef17c46bb4d75890635d26c8c3cb1b2534be2998d909a2317c469747438be21d0a0fac1f503a904fe027813e99df17cc68844418be61102602c1f51809024e0498cee83af01340eb41d9809a07620eec04d03b90c8602783208c2717c430946118be2184230ac5f10c29183e2f8860e8c2f17c430b44df8be2) (ReplayFast.packedGroup 6 0x335407e4f1d868a0c2278dc2e906720c1278cc37b07b13c5e060836f01393c5603e809c9e271744788c4631df5399619383109cb7043c72d8e649e1f01ec05a80aa9e1b14c42bb4f0b82620aba784c2e5062139b60238e6c9e0f01b4038842a9e0b011c1728dc49e07081c271408b822e3972044c0890116146a730c3451cc13c061c980aa9dff00c431d431385ca12841894efd868e0f7a35cc32505ca0c4417e866f0d713bee2ab86169ad716cc68043a788c635aa176c2ed06150e961d283a70a353be606e80ee813f085c04f4ef780da01d41ee853307b13bd6019811500860cdc7134ef383c206bc0df4e59821e3962002c6bb19ea00141884ef18a660e2272fc3411cbd3bbe528847114a53bb60468d129a7302dc69c4eeb955211c455346e387c61b8a774c47115f93b9e2ad8abe9dcb29ec08d8ac09dc712f44f04ee180c6017c2154edf821e399276ec5a10b5605fc0bc829e9db719140d386389db30d1c2154ecb896e26626bececb16260cb45954acd959a35f456b4ed78ade1372542c11f022e2a1276ac28f03b13b4e05e8ed180fa026a767c12b08553b3606380b914e12b360f681e715993b2e19a833116193b2631a865901e93b1e1bf830a9d8b2cac2388b32966302140584adb95b62bcc0f18ae895b707c40f38ada958b2cc45608ac508d62afa598cb31164611b45944b3188e211bc5984ec3950a11c45414ec182620cf42154ebf8cd203fa75ec9e5096e27b275dc98312fe12e44be4eb995fe17745974eb789162aea75ac11101fd2a4e023804315253ace0928eb18b4216a42418485083a106c1cf83209d5b0d2c2714e55815a0eba6bdcac31ac32c942388b2e9a6b149c17d8d7a966b2c541f68b3496fb120424283088cf719ec31b4b7385420b6a580cb35165a11c45644a7986f220561a083068ebf0d04068837b07bd1aa65618aff05b22bc2254c0d11ca9105606883d885232b2458082d915e909e60fb81d684e70d242b8812381ae0f7206ac55708d2137a029c53b0b86342a028c33f095100260218b6d0246011c5bf829100122df42df840c801309cc5b58291008e2dfc2028b8308220fb45c4800b0012014402980f10cba1acc17e836d08da11ac5c38b711702112c06a83d902a21aa2139c291008e2dfc2028b83024601145ba827904e616fc5b98b79081a2df420a8b8b095307ec69a44158bba122c40a440d85d20c22148c04716fe10145c1841117120cec2358b808247011c5bf8405082a2dc40918b83008a2dd40238b7f00960a4420684a917160c640bd8b7b1d5a37bc5bc82d30bba2ddc3af8d60881b01145ba804716fe29e453b840d02f606dc5bd81d91d5b07dc0fc8b7705a62de2148c04516ea011c5bf8a7914ee0a4420644159d5a2e0a206c40d082a16ba757c1f903b13ab60238b7f08da10445c44dcb8966372c2554e858b6a3a12668c4250b86334423a456b8ad615a428d4df985861bdc1518df90ea93aae2e58d0a9d530d6c1e58e009cff39fc3974ea786be10fa2bfc6530ce515f639785e289ff15fc27f857c9d4b340467d8ce68dc71b8c6734d159b5a343c68a4ea39a023a866df85de9d3f116430b4e939d26157274ec42308353a6e18f85d5082d372626185de990f321c6e48ca49d33119408584189d2f177c37c84a29d2b035c1244e938daa1c7a68ac5231a293a46268854d0ae93a3e2a787429d1b17741f74e8b8e021ba2744cce70dd61d2c2fd4d7185460aec6c18d7105b53a1e12e85ae9d033a043ab46fd8dfa1c72742c4c309193a0e37e87309d031b6c2af4e7f99621802668ccd10c0139f62508caa9cf70f9c2224e798b76340232ac31107171abc32a4383871614141c14d37840e34da73bc66301f939d601780c10c4d0006000809c9a6f008400c81311a6d13961a584e3093a139429884e29ce716fc24e466b8d5e19aa1d8c3ed05ca0bf21d5c3ab076139be2a98616918b0b1415e82c1118939ae2388ca49cd301dc71c4e5586fa0f7a70fc0731c3d19060b48c9a839309040e443c78ab632b20e4c5d10c2635ac6f18559078e0f5c734836d18ae39ac627834707ba01bc05980d5019a03445fb8b7716a6069c03d809d0c8a1904333864d01560e646238321080a00a45dc81d7039204021e3ce6f1ce617443098c4d17ee0f1c1e18c5502ce2d4c62a816317363954087817b1771395662a816302a22e6c5eb80dd00fa39540774e739cde315c738c46f189939be2ac824a9cdb0cac31c41c9848215641eb836d1cd230ac02281c91cd6313c1a383dd00de02cc06a80cd01a22fdc5bb8b53034e01ec017809d18aa19141bc8639188a0cc42728c589cd7108c2368bf701aa05ec1ee833b083139a606b83dd0e0f01dc12845a58bb2042c383841e853b07ac0198043022633d214ac29d0b4a0a52733c11b1ccb036c07e460b8192182a731c6790c91398624983089cbf0de41824e5d81ba03c2047c08f0161396e332865901e1396606d80f10cae395e33187148cbf19e432f4e5180f6394272ace21013938a60778e2901fd39460558e510c9d394e070813b01fe199c3384e518c860272301ccb119ca180a725c6a50d461a5c65886029c9316ac2d0829a9c8b17bc72286ef0d361d5c3014e458b121644717cd0b198b3314158445f86ca117c2234de583fe071269cc1111c5a0384328866701fd))) (q (ReplayFast.packedGroup 6 0x116c20d4e9d830e3a7280ec14520390bb617582ed088d4086286901aa03f17442d7501d88b61102808cd470e153e1e7ea8f8684cf099c2d7443f887e057422346138c26404430b501b87ce406622c8446a02f170c805501588b60f9c2f9841b030e09846774df19a4e37c2809c23b1ae13a7e2e88e9ea023153c310500f850e03ec20d500d863e17542aa8dcaa0170b147ff50099b6218127aec54d1eb91c4623d854503961c42803c4d11c2140160e181c103ad3d762688f5d0929400e375873e9bfb1cac3728dfca00315441e585789edf3d6c7b74fff8a92342a7fec5d71ae93fee10482b49ff314b46e74ff7868a2df27fac59d08413fce16c8c549fe305cc064819a9fdf07dc124454388f60d542a14fed88c2137a383c0710e0d3cde2e982cf1e6d3fae23386128e8711643a14fe98ba60b3c6bb4fe789a215e27f2c4611ebf05147af4f958a660f2c7ca4fe387960d6c1c244df859e137a7f0c2cf08ce137a73bc2a3057639dc7024cdf889e337c7e84e778e7618c416e4de981b6043c73b42b7856e37a47024fdf81b639da7eecdb91fa13e262a984aa9abb1b6c23fc2411f110c361a1830c829305247a1447d826a04dc1f185b70576095c2e38e050e621cbc36c8f810d1a3eb41f8847d08fe0a1414380450c4a043c6ae4fdb88ce185a2b0c2410ac13f6632b80ee9faf03544984fd5807a00ec24e4f97889a10ca7c3cf871f2d158629f85609fa7174420b4fd1889e34fa7e7c2cf1ead3f3625a8e109c0b171c7024ce387c6338a7e5c505088d3e862968dad0476082c7d087489d1b32d417d8e8c9c1711ec7054ccf999e125a349c69307dd3f262ec8d648bb71ad42dd85e908f232d417d872b0bb60fba7e3c0ef002619726f8c2c11be13f1667284f884c3098428885ae84c3097c1304fc381da05ca324cf4f0b5d13e627c85910561110e1b2844285530aa4324809c8d2712d417884948c931a4c3244fc181aa27227dfcd471b593ef61a786ee9f77152c3774fab9c5a04747d54fb9809a013c2594fb78cca18fc09c4fb58476224a7d9c35306e53ec627983729f5f14d424a4fad806200d41fa4fab866a37d27cccf9904613ea61dc8f429f4f0af410782b4870714a438086811f4e086c178809707053e9e294848c894717142514fa587ce16ba2a1c5430c653e8e21c84fb05693e86340821a9f3f03ec21046298cf218a27cec34306093e6e2a984ac9f33071c2564f979ce6125c1a283049f2b0d6c1c346fd85f61bf2207c533081d3c6e78d84989f2717546ba406d80e601b412440cf819e029a7c8c52f0ddd332e2df8cca9f1f130c5184f8d87c60d4c21c46fd8a3e130c74286fd0abd0bae175830a9f17080c157430986860c227c4c53f0abd332e29a84951996125a7c3c1c1005522b611d824111593e16286844697f308141294bf397f20b4c16a8bf2987712f450f4bf998760b5c5fc4f8387c610e2291c52304353e062f683e30e51332e0e08cca9d570b0c75547178a9a15e438b8d749eff12d42af40538482014a7bec0ad07553dee2618f3c9ef3172c6588ce51a1613d46824f778b86172c4774f75847213fa68bc5250b72123a130c5ad04c2345c2234f658b8616cc35286a31c7718ac6588e3b1a013cf629f8f3c9d03171c7b2443786a610dc6c340538a76147c02984c31d013dce1078d871a8e34127b8c4b91b153dbe680874119ca0afc2e58d0509ea373a7b0c74109ea3d826a0c2411a813db671b80528d071a0c3a64dcf9b9e342a771c4c31dc503c608b80f09e0b0c947824df98b8637e2744c44f1d113cf62908f3c9bc3170c6f04f2981c23ca2272c20709c9338e2de8ce29d5714ec7554f6b82323be2780c0bb1e01027e05f809e86270cc41894f69822a03fa728c0b51ca10ec619483b09b7717146dd4f578b9e3d5a258c0cf096138d60f08e349d0b147c7424e918a623a42715c5d71c552cc60fe81c4894b17242524715821e1c52389c5c90e251c362e8870c856f17bc15b408f8196023a004c0410011103619c840c8193032459840d5859e03527b3c34316f939be2e78e6e83eb06c40fa413f867204fa602c03b18093d3e1308f4e9ecb0a8c2f04f63835a06ac03c4f6199ca0ac27afc35f0892110a7aecf1b09553d6e27484ef1c5d3d662eb84b29eaf119c7374d5584063552013c307004e029a258c1fd04a500461a48571040a139a002c5d50961000e0238011000a000c33480fc9eab010c08a86389bff37fc0e24091819602c404780909ea7119420c4f51824218e217ec0350d6218e400582fc849b035c102857104993d3e12f802a805300a40e24e5f85d2397a7a6c3a31e9703341ec4f498aa20d6c299851a9e8f14ac1a983709e8b17446bb4f43869e0dc27a0c4250bc6162c1f74f3f9a1e158279ec2410abd3cee19d83209e3f38b40708f1e846714fc119488b8a6608142b8888b070137862d98de08e33083c38c4f398a9a12aa79bc4610c253cd609d866d0cad396e06d8e5a9e67190c78a4f318a62125a797c07b016a0272796c077085539961728e649e570cf403c4f0181023c02794c02f018a04440218f219e42189a72bce570c4d3c9e1b6809c9e4b15641eb4f1780fa03046b48f169cef03bc73b86569e4704bc21542f5869610aa078c07b00ae190c32c809d05ea03c2790c66301fd19ae33583149e3f) (q (ReplayFast.packedGroup 6 0x24147e88db920c123362df88191fc228a240ec2cf119920662df8a2513ce10942d8859f0b2e170c80587570eaa1c2436a8ccd20c2178c25a8905054220642298451137e2814708810b19fa287414d830f038e409a40cc5bf144a16c44f384250b86402c3aa86d50bc60a9c66681f30eb218bc35a854910322074668847303520cd431a865912b638bc2c9825b01de0fc2491c54708aa1802466c9050422256a45fc2a1053521c6490821111991eb6483821112b91eae4f189f3097227aa3d4cee31d791e9e3a486db1e7919ee25e84b71449174e4a9894712b6338c49444cd8cf613322d2c73f1d16381a29bcd0f0ac1107e2d183bb828a117a1acc2cf0ba50a663158d8684cb258c0d0c1a112c1073e22d8ea68343073c4b281a108a614dc3d587a70b8616cc30087550ea61d6436a862b0c5e25042128cd1199a178c239904f1b0e03140f9811d0776374a0e7c1cf124606844af854f12c23f8445f82a30b8e3f944a6844f1b6e2502131c5c705461d1c3a086910daa34b47028ce70846164c80741cf839e25944af854f12c23f8465c9091117d073e0d0853708a625842e18ddf1971068e2288dda834325040d088bf12c6258482f87310c561c1443841a1926614dc06a896503420ae40d1892312821cbc4a684511b62181a0d1c93301aa25940d082b9021609f42328537034633244a684510c0e1d4c372894107c610d45e5843301c20d647db8102834724cc4a0896301aa25940d082b90a6e068c224894c834711443038dab0ea5068608584650f521eb40d085a5083e0c6c13282630345068608585d908ca1ea43d681a103f2073c68385ad04ca108418d81a3805602bc0a181a28343042c2ec846503ae098c0d08cfd08420f844a680d512ca25842288de712c506862ec810b05321eb43d48465062e423c0d080ad055a01e2847c5d902160a64096908ea1330d1c1d550979962402a4afc46712be425631081c8a1270d7c80d45378a6e13a42a489651fc2258445f89630b663404848c7470daa417c4a0508f835a01e2846c1f7211706d40ea5089868600f402480cb1aa9421e6278b9b07da3112603cc07182a0fb45c8508585ae316a31dc11b01ba18ea841c5332103186c2bb507d87c60fba83dc7470daa417a82cc35b07960e02699c3cb0aa234ca7d8cfb10ab9374668b86ff1b0d333e6b48ed28eeb14c46fe84d1199d0a1e83e85b32082095c2e382bb05463efc277907b0d1e1a943989059050e0a1416e82db1d02044406181e3066e22b42ac87750c6e3dcc81f8dd09f7f3efc6c1507f86a61bba83ed041042227f283dc5b31c0a1cc4277c6970c5634142778d00a06b120481a45438bda150a207c5f3081d014e16280529fcf14c47f34e078b7a381a813c5c9204d3fae2e88fea9fc714cc7f14cb58b7a32d283ccceb00f201241d55077808a364a83ac4b5097212ac51a507380de139a838c52720d940fe12b903f0e9d41be1a383d89f13173c7c4472987960ea22cac4250b6e1ca42ca5051a0a2361a836c2fb1e8512662688498a0d71d243628f429d0712e46d98e83199940f62aa903ca0a312e48284149869e05227a1c3b71e8539de29c84bd1ced41a66a3874ea0cf14e42ae4e538102394a828cdbf19991be637c8ccc9d2710942db86b50daa1a4a73bce9319991b5e6968fd08cc31a8433080ee8b2b165439886d70d271a4c6664e29821e1a32397c145198d1a3606d8e2889ef1134239447d8d2e0ade10782b085670acc2fc421188fa095c2e382bb0546417c397868d050e1cc434b84250b6e39dc15b82b102220844729447da0be1cc421282a30b6e171c12b847d09ed17562ea9050a0a7114450950418b8e414c820506588a22772831c6ff1a01414e8299062860f0ba418350638ea61a5c6c187550daa417c44650618b8e279c1518cbd8b6e32f282fc4250b6e381282ec551075932fe65f8e10a0b712d46664fe78a9a3f9a24ac54d09a212541bc85789c771cc471d872e8c5300cc3148ef2a0b3011402182889f7b14ac7de505788f2149c82ac5ef0a92083c3774e9b88ca3a6a278c2570bde11441f184f09b9316d46e4448f8b6a149c247503d863e40f2829c5c70b663dba661c4531985414618f8420a09f114c1de8472a09b04ac0b94f6f84ae0b247b7504b8a0a14342bb4ccb8a9a12ba38cc4d50baa153424bc31909550c0e2a48718838314d42df84950606125c0e08ccb1b463d3c07b8141021203aa810d0210e853e1e29885bf1f0d41267ad8dcea08f083c34a50459a12361a34ac695056137f62a68dfc9f3712d40e38f9a9f03041421544f78dca0f8c21c84f71f01410e18d82ee9e3707d478d5041859a3ffa819c34d206540fe0e586990d220a1281ec5d508b60f9c2108417095640b608282f49bfb14c48164d4f86920f62395c20f205513c66a78dfd0eaa13c4395503b841a388c81ccd4705613e461a78f909b6716dc6d9502f821617642ce859f205d40de2e18d309bfb17b430087551bfa1d4a81ac48309ba2d02819c133088d40c61da8f749c5f0b2c2a4820f1c5d40be8128d0699a70fc46698432a05b13442bb502b8a960d3c3194fbb86aa3eea753c4491d4d37862a48de0a05312e42524dd79c22375c74d50278a82129a6c4c20d0a5a3622812c41b1d821082802c5bf200a09ea2e9c5d30c25408e2ec83e70216) (ReplayFast.packedGroup 6 0x3f4437486cb0db6087c37744fb850a114451b853b09f628c46a287570db6212a278c5cb09e113ee2aa828508a228dc005851f13f20f8c2cb8a370a76369c16286070eae1d4c67b86db0dca11fc21984b509f63e62425c00b0a3e3502410c4b5096e384451848198a76181a3d6c621074d1d0e1f18ea48e77116475346d3a0c632d2262c4b720cd0a161428a39147a002c426884b12de090429f85e90a3e11e415e820f1b0e1d243a0874d19ee1b6c3778ce50c6218b471e856108fe3e9c16d82df03ce02ec1c784c51c5a04746fa468f81aa23bc7b989448cc317a423c8fbb0e92361a142c00b0b62165c31082850cc217544e489f3146e113c1f185251d49048e1f181228cc311a465745d588ce0722277c9af077a1582142c62109de0a145088f3712ce3dcc48842858a4a361c3a486db050a07242b08469077a26d2277c621146e285c142c4610391048e2278ea48017048c2df800b113614b4142874119ca1d243308a2709de240c2f4820b0baa280c4ac82bd09f23eec06a89bc8bab16fc005889b0416048c142874119ca1984513859d12b20af47d384f9026617a422289950a5640ac4de845d0ba919862df800b12b216fc00582bf02462794307c549041e180c3a08e0c89df16fc005895920d20a162df800b13ca3834091400b824616fc2d885970016183c47485c705460b0433089e9127e095c277903f0d1e1cc44f082851f363a0234acdf11b59198600585bf0c1e23a4820893e8c1f16fc005893f0c1e002c2df81230b6219846c689e88cc3002c2df820f0c1e048c2d8866113aa035416789ab1a021d042a18f5713c1198633081330b3a3fb42308f848cc3048c30786339f4e351c6b5460f8b7e002c091852d110d002e091800b0a92170c43c82c5001517d62d8859d1bad17561b28446896712cc2558dcb03a2139a265c1c7117d002e2fa800a837f148473c40839c2215b4700400b810606fc73782b90016048c2a985bf0b62167426f85d5042223d42fc87410996339422f81331f4d132e09185b10b7e002c26581be8bab002c0918083037e154c2df87430c1d132e2f4821111ea23742fc820f0a961d243a08ce51f4e13e40998fbd212621c2005c425010606fc2a985bf0b3a17d40058cdf09be037c498821111b9037e7088e9b205a1752005c1231c1a16c40918425099606fc04185f51bc618842ac800b01bd132e3a08d2d099517d623381be89970f8c6d585f5086a1cfc21986f30e8e0d5c23986b507de0fc419680dd022e198417f41bf824616fc4ae81bf02663e9c6a6874d1c1906fe091820f0b7e132c15c85e90b6216740df852b1b8e1a543a085912056270422f8a0706a618cc29f800a837f048c2df84cb057216c42ce8997037e111450341bf841e0f8c2fc87490e821d343408d2d19ca18c47d182b1026e096444f852d1f4234a411d8219017a0b6c0f581bf1cc60272359cf8d19f6371a308d0111c45132e2df87ad056b042c2cb826f19e5020e04181230b7e16c4212861b0996184435988211446257421286110b8a083c00582bd1c1a1d1c3a0874b0e9a1ad436a8ce50c5e18c466685e3056a0ac425a84c1097e0a9c071859307e2253423b903105bd1ace2df81230106132c2a285c50b6223342e28545058a3fe443744cb943e170c2a488cd04c90b9e018803507ed0b8611c862c8107048c2df85b10b2e0b9c3108559084a224400582e1034e020c06fc1230b7e113c06f8431a0be1cc43158e0c85c31094310854f1a92337c2268613057234a406f905f05461cdc39887390e761c24315862f0c62371c23b82e110320ed411c8579096a362c13240df9fae22f2005c3e3084a17a415e820f01be38343a487470e821d3435a86d519ca18c47d683f107de13e415882b501ba16342188ccd0bc60cc415282a701de197436986b309961514377852b05fe002c67a81a9047e0b7a448c2e7084a048c310854f0b7e16c42ce894b057a083c70687470e821d2c3a686b50daa3394317863105620ad42c9858d04b604cc7d683f107de33342f18331096a0a94153894d1a5211d423b82df089a0ed411c85791f9622424a5c60f05ce18842a781230b7e1d0e7f68fe5117a248482f8dbf1b8d183e2df894a85cf048c2df85b105ce183c4af89571296153c3a1495f884a18440e4846113fd183e1738425024616fc2d8859d0b2e0af41078e0d0e8e1d043a5874d0d6a1b54672862f0c620ac415a85930b1a096c0998fad07e20fbc66685e3023207cc198894d08ea0b7c22682410c1e34442868447140125360d480ef0cae19743368cf5000e04ea173c425024616fc2d8859705ce257c4a682bd01bd257e226844f039232bc4dd494d884a048c2d88d49034e020a173c4250b62165c6bb8d11057211346a481a701be020e70683e30e8e1d0435a8d2d07e210d465b80dd01de020c67c865681bf36ac37984731a92069c6f583e3041e38343a387410d6a34b467283f107de32dc15880df01de0cb4173865d0d660bfa499c2a31eca0b72466c2bf10f3342c40ecd091c19206629988788c23171429084bd1d45048e2df8819145228944f384250b2e233440e8a251aa218446bb8a1d0aae288426e89bf048212f41de8ca7193e31641a38122919b16fc40c8a290c42153c51289e7103a16fc51289e7103228a42cb861708c211a44668a05137e)))) (q (q (ReplayFast.packedGroup 6 0x1a3e2cf8d068c3301fc005805313e9184649c904111c5174e820890c8abb34b46ee43db9fa20f6c49144ef9b1e36ca1f2c5cd00fe16fc277855d07ca10942e943e58aba13bc03f85cd0b86002c15f86050eaa1b5430883e5133612e466643e580fe15742ce83b907c918462e186050eae1c046d986110c0a1d5c3808cb5201212d47089057069e26da308c99b201228322aec4ef00fe17342e1800b08f226144a389dd0a4e0d4c15f860520aa1d5a277c55d00fe170c15f86050eae173400584790b3a0eec27789851362149c1a7905489df16741dd807f07cb109403f85b10b860afc30287550daa178c153800b199a132425c84c7096a13bc3ac862f0eae33dc2e6859708e611d40d482d907ca26844cd89791aea151c0e3862c87cb1d5435a87570d8a1c04293906d07ca27122aec07f0b9a002c2ce8929128e149c21283bb1272157483645cd801601fc29285c30b620b1470145a5884a37e22aec6c3198513ee294875089e30c6c1d444ef8b8640dc71b8dc887cb0b9c27786350da2196417d8e8d07ee0f9407744ef9c221f82266c61b1a6512ce259854d0aaa272a259c8a10aa22712144c00b208a405c03f428585861bda03fc07f00160a146c3874119620a2466c43b988ca037a1b8c2bf07710a2603f800b050a14942d8859d08a611446c68370850b0a2414288b0888b149473c428580fe0a244fd800b0a4a39e414282890966269c4fd800b00fe14942cd85990e921d043408d2d099a0bc42228a191fa227447a48fe30412025c10d82390c3634ba222c445099a0bc43a08d2d050a0a2425989a709de051450c44ef826614cc4fd8fd11f0627441a683cb1fc6056c1c04445851212cc4d3859d0889133614485b113f601fc3a487010016149424684b50e82339469684b3134e0a1430d8d3313a23f4450c835f19de116c099896f1b06184448b82b9205d12ce03f828913f6002c29285b10b3a1c14154874914321b1483683bb13a1129e1a6844687eb32dc3758e168773181c30284f51c650a2614482850607153c7f0428980fe0c0c144800b0b3a0ee41fa8f73077623821fac00b00fe0a2418183b90b3a361c3a08ce50e9214942f484790a96083c7d386ef02660d3480c43b99ee623ea181c2890b3a0c0c1b8c93707762542181c9450512002c03f85251b0e1d24362906d12a23f94493428986062514144807f001614942d8812286070a2403f800b0a4a17a423c85b11a021d24176c20f1f750aa66c387470d6a1d2436283e305f637ac7a3846b07dd0a26144807f00161a3c03f800b0b2e0a246c387491e220ae406a8469050a167415480df19ee14942f48479041e3dcc48585450dde0d4c1078f7311a6242c6c885450152352c43142a987c601fc00585970512361c3a386b50e921c2406a84691e220a142d8859d1182037c13285450b9a072c253830f1fa61084211819107de364417d8926851301fc142854f001624dc7b98fe111c101fe4b6828500fe28f4176859d0512285c1dd89cf00fe28f410785ef13f2002c2a5814508f2424c4d2814985f6149c0a4428980fe28f423389f904ae0aa42ce83031fa2273c06f8a310a8a17340e582890e9d0c0e3768d4d0e9d0bb62a78fe112290aa615e896c80ff01fc165896c80ff01fc4b6429985e23f8a03fc07f122a0a644fc85b10b3a0c0c2788133088a285a03fc07f0533002c4d2852713f20bec14c884710860a142ac84790b6216741b88a1708a20bb203fc27d0a920a64005836d0c06392c33e88af0a5208ec10c821b1c8a0b7c16d81eb00fe02f40d382a886eb0f8c17d83f486e326942f583bb139e151c0a4c3b702910bb61a983e30a4e0bec2f584790b4a1cfc67186e90dce1c0436286ef0d6a32d41ba83710a820fd40f683350182046c2664299841622ba144c59d0b2e1a6c34c87090d22129c144830f1f3d0a16259828500160bb44fc89f313b614ec36083b90b9227b481e852509de0a6438e43b9801627e48228d0a85db0bb425986c10aba26d4142800b09f614941dc844d0b62167469180df14150bb61dc844d0b3a3a9c2ae82ed0e5e2722176c00b050a17fc30c83b90aba11342df86c912ee0f5c17d83c318fa051417646c98b3a0d9421f455d850a114c1dc44fb8772002c51b851f0966285c22682850b3a114c4e7845f207a2084518896d09f61d5c69082b9059240bc48a44fb8a7616742cb87090db61c4c2ae830f076a10840c283aa87730a1400584fb0e4a1b2443889a50772212c4e748718e4a21362ce81ce90970a142ff8619001616fc81e882108ae137465646c9801613ec28f8e79050a13ec29d86c88e4b0a1427d853b0016147c2598a171cf21b263a08cb10c0e1b061628284877314ec28f85eb08f20bec1dc8fa902921b0436386c90e4a087a27dc00b146e14942598a11050a167c2ce85971cf21d0465884fb1392151c69586010572172c4888d070216116c81244fb850a17fc51b800b0a4a39e43a08cb11a8a2284259903d142112ce14285ff001616fc2ce859709f6149442589f30346346c2e585c91392244425988a090970a14228884b050a13ec00585250b7e16742cb8d871a361d044d78cb11a6235147bb89ed09671554708831f1c5612cc1a58e9a909713ec142853b1b561d4c66b44fb850a17ac005847913f228dc28f853b08a213ec4e78355077a) (q (ReplayFast.packedGroup 6 0x384432387e701360e5410a8f90894f132425c84c7133a20cc41889f107ef0bec1f185251b8e1acc3a487470e021b1435a85db1e8e38741ba83ef01c6030408d8da8863b01b400581b50a4a01fc25c80530b3a0c744ce8a0f13e239e43a486c520da0eec4e3431d87ee01fc0da806d01be014c65c8749001614942f484b508f238444d9834f06390fde2df85970a9a12d4255840d00da037c00581b50a4a01fc2d882fb084a39e43a386b50daa3d0430d83f6856b0ed423b406d909a002c0da807f0972130c25a805300da22844fb8a15088a1d046968fd1056901b6426800b036a149403f84b9096a014c0368a0f13e239e43a08d2d1fa213344e3406d8b2e15347dc84b51aea14cc426800b036a014c30d90831a6615d411c81f7076a0f4c1ea845f094e20040368078894f01fc0058425088a1d2c31784f70245117e0e389b913be255422282bd0e92152c67b862c882f31142458c1e87e70bb44a4431d8ea2223a15ace11139906d630d81b4846f25c41088918836b01fc02989fd084a002c2618a3b097228d42a684b5036a286c70889d3089e3f446718d2d01be1bc42998575076a359a0dac0530b3a06d41dd89d2836b01fc02989fd0b7e165c0058237081a130c51d84b5097228d46ba854d063a0c640da85750a6637044d441b5871a01fc02989fd084a002c2df859b036a27f42bb85331dee22cc60289a9082a10ac17d8b5d1886085c61041b5871a214442980d707b2103c0da83f28513032c7f742378972130c51d8a350a9a41d20d3c00b0a4a361c3a486c520d9048e005807f1b0e1d1c36a86b50e9233dc1f185250b3a3a9c029861b0b621094091905f07e2239411b8289034e3f7c15a810b179d0ad61b6859f0b3a165c237810b205e2f148128bcd05720df414d8bbb041e2d240e382d91ca208ba144c00b00fe361c3a386d520be014c2d8852502462394212874d0c621d2c31787490db6186c2df859f0b3a165c23b83b5021640bc210902505720a6c7bd82df00a23dd44e6423792aa048c49d40df8b3a002c03f8053046e261c4d484450e82339449582890572083c158858d0a4a18cc09987470daa1d242f484790b62037c2fa897b0a960bb437784a713210a2603f8053046e261c4958211056a235a06fc0df08b6264211bc00b046e0a2448e8fcf1ee62322144c5531fc2002c14482371b0e1d0469687470daa01fc2ce8fd120be0ee44634289801608dc29285e900fe11e42ce84450e921d1c36a905f1f9e232c45a83bb08c2231c2a58633041e40cc377423780fe261449482111f9e23520d0d07b1b0d037e22684650e8625ea029c23708a6014a049d02319fa0cf4391405380a608dc226859d09de0a2422f809312f224a406f82bf0342266a049c41700fe173411b844d00a6167421285ff0016167c2cd85971272410415f81a111c61a4436484b3204633f4085840f1d82024c14d445f88be111c1af897889df01fc2e685c3001616c42f584ef0c12371a2f5c2fb0b8614ec2618e850dfa1bec3808cb10e6e342c16985e089df13bc20b893889df1734005807f00a608dc226859d057e13bc36483bb001601fc2e682bf09de41042938053046e11342e185eb08f216743ef87e3138a238c67e831d0a92402c10787570dde1c041a68cb5088e12d40a381d31f251b264e580df14591a462e1869089df13bc69045d38ba60992361c4b90e25105e2ce83bb00a50fde17d83f719060464202868d177d068611b844d00fe002c25c85c30b6216742cb841680a70684029800b0a4a16c46c646c1857e373a348cf6d1b91014e11b845100a50b8625c8e9680a71a444c781a1057e01fc2e185ff0016165c2a480532016284c3ab875519ee1b5436084b509720b8450646c180fe17342e185b119750b862a68d752106071c1704691834201fc2e68237089a170c00584790a4e402c3ab87550e02415436a8db3069e28342fa89b68d1f114c49746258dfe371a0d0c5cd046e01fc2e1800b0b3a114c228892f12a60ee482881a08b9b01fc2e1800b0b9a08dc22986250b3a0eec4d84625846e0a248324609a12e1d022e6d0452015105e7218d21061e1d5420b86d51ba916962a883a8846f173411b43e5843a02fc10c4293899207ac68b423780fe16c414985a5046e0a4c03f85c3001616c480587550daa0f94347890c87cb01fc2e1900b0eaa1b5411b800b00a6244c14983e50bfe16c42cd85970a9a10942ef84b51c2235d484188e3211a103c1ed88fc846f01fc2e18609057e1b843aa86d50d6a1d5c67b8293001616c42cf8597021610942ef85e3098e132415082a7053615240e3823687e70d7c0a38cee846f0afc11b862d008208fc66d8e2f01c602042c982590c4a00c401a83f28c4b33d431a865d0c4a0bcc07783f28d1f12e465d4609852601fc2e1800b0b62182413284b91a8a1d5430cc6d51975182603f85c3058a1b843aa86d50eae33dc14983e50bfe002c2d8859b0b2e152402989690a9a10942ef84b5095a420c70881c7047224e41188209081e0f6c4a9429380fe170c805861900fe170c0058597052612d425c89ef1aea071c304888c85271d5436a875700fe170c2d8859f0b2e3a042ef85e111e20a846b2870905421a3c4a382c50a92108c67b861900fe0f942ff800b0b7e16742cb81c7052640a431689ef0472153484180510839) (ReplayFast.packedGroup 6 0x1fc6c387470daa1d2438480110b62167404c84b90bbe108c233806c8133014c00580511b0e1d2429285e908f216747b988eb07720bb446c406d9fa60c3c723405181e60144008806d04de153c13b406d8526073c079806d0016014c292801100fe11e41378fed11b2026446442938b3a004439d826e84ef188479b88ec84df03cc028801113b20c0c47341cf81e601440088943127a22e42a78fec81e701fc02985b101e60a8c34a886a81e7014c7b9800a813332e40d9874080db014c036800b002202647b980d511cd026603f805300161494008859d08ba0d9422381330c6501b62ce83bb12790146029800b1b0e002c03f805100a7165c0298011128e01fc30982cf11e2404c446405388ce0042028c4c30f4d00460298051111e002c029805113fa149403685b11b0e1d24380848d05e2082c04c89f70022261c2f484790b3a03cc4d98fbb039e277a079cfe3012e3e8204cc20b0b62002c029806d00a2091404c8011130e27f42928d870e921c0434086db091a148c2af856305e2025c29e83b5070a0d6c4d9409980a6014400889870a6627dc122805300a227f400889870a6627dc0058d870e921b6c292806d0b3a157c29c853d13e20ee44d9401180a6014403f859d00220edc4d983b913e2171402980510b6201fc03689fd1ae61d1c36a8011076e26cc00583c50a4a1d24380848d0b3a0db41dd89df08ca112c17b88030ffe165c2ef85e1084611ac09084710526189c32684371c5a2e1420d8179182d004600585b100a601444fe8d730e921b14292859d002233747d989b30776277a008c05300a201b41ba836d05320ddc225842d002209dc0ae888f0c3602645eb80f3173500461b6837500da0a641bb844b0c3616fc1fb8011085a002c029805113fa149403685b11ae61d24380848d05ee01fc3ff8277175a09bc0b4815d18ce30741f98bec81e7037479a80f287ef10b4005805300a227f4292806d0b6235cc3a48701091a0bdc03f87ff04de09dc0b4815d18c22e946088be307e70a4c153839581ba25321bbc377072a32ac2b88c9a872b15bc2b98c9886ef312c62a856d18a50a6603f806d001616c4029805113fa35cc3a487010532123a1bac00b00a601444fe852500da01fc2d889f71ae60f0c3a487010d8a1b6c24785631f620a6610b888e842b11e427d41b38bde1caa0d3c5c520a1048e65a87010e6e1094666858b1a69038e0d98212811f0dd41c040518b32038c03f84250b620854036800b0a4a39e43a386d50bbe171c3a487011a2e179c15086b50b160fc40d385330b361d2c3178cb505ce07ac24682f105f2023c02883770aca146c1a68299081e08e42e287411a5a0e547cb8122872b014c005859f0b36165c1ca845f1ac90dde071807f084a085400585251cf21d2c317806d0e921c0465a85b10e8e1ad417386d50bce345c0f5848d05e20be42ef858b0b8e0fc40d3808f0a66186c2cd859919560fcc28d83770ae90fce036861b042a32ac02880e30b62002c2928e790e921c040d38533091a0bc4286856906eb05c41c2405181c601fc21285b1042a01b400585251cf21d1c36a85e70c361d2c317805109fe31641da82d908ed0146071807f084a16c410a806d0016149473c87470daa177c2e385e70542069c299861b0b8a1d2c317805306ea11dc23a83b5089a15ec2a68051121d0dd6071807f084a085400585251cf21d2c317806d0e921c0465a85b10e8e1ad417386d50bce345c0f5848d05e20be42ef858b0b8e0fc415081a7011e186c14c85c500a6167c2cd859706ea3a241ca805102160a6c22d82d908bd0e5648788ff0a9a103a047c61b0a6601b42df8519011e0e0465583b500223fcc23b408f8a32143c30d82990a6604640368171070a0ed42398477089a0e54047857100122da45c58f2f017a35a21cac61b0542002c292805321060dd47448051089223fa028c5bf0b3e16742cb810b0536014421043758232239416c810b1fbe2ee214cc53307960d6c7f1817107010856029807f046e038c029807f042a286c036800b0b6210941f18d35135214cc1ba87370e621a0437286d905323f441f789d30aa20e541789058872b014c4b888b3041a002c29480970a660df4504831c86eb01fc0298971042a286c212806d0b62167c2ce8ccd0bce16342e282a1146a341c1dc82b913a63f4410786ed1a9a0ac214cc3e30dca1b647e883ef0532274a10ac59d0016014c03689c304290c7630d857a842b26a41dd8527196a0bec4e987030d8e3d0a0dac6251969069e005852500da014c03f85b10da6037c4ce8d6b0b8a18643a340e38016069c292806d00a601fc2d88425036a038c2ef896b0b1a083c15e90391ad5038e398862b01c506d6036800b034e14940da8d5d0e9106d60058445034f01b4029807f001616c42cf85971476147c4b8821112321094085853f041e11fc15e82410e3e1c6c36a8d7f0bce132c11840e3888a28ea036c07f0016130c02980e3036a01b44d184b9145e27dc25a8e11034e2732071c5b1001601fc02981b5063a01b425380df01c611e42f485251b0e1d241f9800b00da16c403f8053036a0c7425380df01c612d470889b281c714942f484c9098e12d423c83e305f6371c35987490e8e1d0438086c50d6a34b470385db1e8e38741ba83ef1f5a1cfc07180c100fa046c1fb80ef0cba))) (q (ReplayFast.packedGroup 6 0xa5a304c483090e182413c86090b3a16842d5817b052d182630d84b70b4216ac30a860902f60a6a30ac5a10b560a5c304c50909021404241857b0aee0d240fd84e28bef2bc456a821714a917d6567848b15d9176e241848704f116fe2df85db0bd7042c2ce45db896e12d42808509210116fe25a8501096e1424840861b0b7e12dc25a85010a1215d42ae8ad909162c542e6c34116f916fe25b84b50a02142430d8575040612042418487143e16fc59084a103ae2baa2dfc481104e208c06b8203067635646aa8eb28b6327c425c89fa8b3f36146c3459d8906121c13c8e488b333adc55842e78a2214041734147890e12140a3448da0c6123225bc61f096d147e03580630b4216a42d585a70b36058c0a88da4896f120424184dd0a3e12dc5a0459182ce0e022c5cad915ea085c52d457d8b4216a42d585a70b3605ec0bb8da48ac71204241807100de138225bc483096d051e0a38d42896f158c26184b71465158e24084831876289a2afc5ab0b3609ea2aec481090e2cc22a9cac71dce2ad228fc5530c3a120451184830a3e28ba2a9c481090613722a1cad509162c4229cc511090214042428341070f0e1c18545239576293455280bd022e333a074c0e91dd9147e11a84b9168114662aa831f1eb11356783834707b9125e26a849689f70d2413b44f781a6356a277c3471aad13ae7278746899b14b46b544cb9832326c2378ca8899330646518471193512ce62a8c7305ae3062253c24118a912962e184510b6e10942ae857c891f2e041cc8c8888bf3274647839317110fce2e883e707e5068e0d187a088bb1544027804906b634f2222c5c50e890e762a88505073a15d21d4c33d068e0ea221bc20b1a950fde2e28e8287e7012c0278420879b1f6c3ec802a878b0f144b584530e5e24d21e2c5d107ce0e543d887af06d20c621cac14519dd0dde0278f2a846b259c4f98a37072a16ec1bb8a39046a28441f38ea7133e14ac6c64395846a116c508437786ee08d45088839106e09821bbc235028a284211ac23508a2113c51c87ad139108d64b388a9146e0e5411a8a3711520e5415c820d0a5a0ddc3a084671cde28ac2a189c90aae188430a4395841a0e541bb87411a5a3394158859304ae339c7e08910872b28e47078d0906ed08d615f8a38845f08d427a822e829315140a4422d8a9208b21bbcdf70bf10dd604b8fc286e3348434584a48633002c2f9851106d61922130c00b0be60f9c22c85d104c2406a17bc367015e0eca176c2bd18810b9e0518388858f17bc68087490e823f1417642b588f2149468f8d868567163c2c185890b2213aa13bc4830902138a137cdc70dfe381a116c5f7045a161c662422d9a1616042fb42278dd61d643768d4d06e10526163874f0396360411840f3841608ec38840df845a089a04cc5f31f4901fe10682b080db156430f40538b26162c2c282bf1eb641247b08d0080a3002c01d803904f500461e68e548017014403f800b01be0684036859d07720044005807f00a2014c06f8467088a1d0469687490d8a069c04c88b720e23f4413b8ea7117502662ce806d0772004423385970b62002c03f805100a6037c0a4854f0c2e0ae421284450e8e1ad417385250e921c04079874b0c5e1d0467286d519ee069c107863304de0ac42c9858d04b2096c1f783f10bbe178c17d82f3096a132415382770a660acc46d8395056a0262159c20f0a4a198409b877f1f8d01b600884670b2e16c4005807f00a2014c06f81490a9e185c15c8425088a1d1c35a82e70e82339436a81a70a4a09943c3820f0c6609bc15888f70b26163412c825b026e0fbc1f885e305e601b20a4c4450e921b6c0d381491ef624220a4c46706e9037e03f805100a6037c108800b0bde083c15988e30a96052446a80110b2e119c30982f7063224341bac6211bc5052623c814886330044029805100fe037c10882b311c617bc00582f7121a0c640c3909311fa113c69f83550dd2085443243198022119c1e287310d0e0dd418c870d00a6014403f80df04220acc471854b084a16c42ce8597083610ac086812b07e612d42b785e706ee337c22782d9176e3f7c5cc43f3857a165c6ba81c70c5a08ec43243c581be014c028807f04220acc471859d0dca3f441bbcea711f90dd600884670b3a165c7c48421205a3f4a17bc01108ce014c028807f01be084415988e30a96109400585b10b3a165c2e284b905c23334187873108421b940c38fd1212623f2159c05100fe037c108842500a6004400585b10b3a155c23183a70c420ee4149890d0a8a3a0c17088d5061e073e1ad872881bf014c461801108ce002c03f8051056616744b183b91272417c39b87310d8a1b948388fd1039e037a159c5c709721be47b842999fba417a149c5c50b8e2432137c0110016014403f84450e8233943a386b50e921b140d384250a4a16c42cd826f04ee0bec83683ef0b260acc81d8133198e216213bc0df119d09be849840f02663fea0e7cea712a503ce17c84c7091902662a5820f0e2d01b631182a71fb1014e00882cf0022165c02940518022165c02882cf00a7119c309405180a6002c03f80511b0e1d1c36a80110b6216742cb806d11723a0425c894107723d5c233892d0572113c131406d80a6002c03f80510a4a1674036858b0b8a171c47583b91d122362036c0530016) (q (ReplayFast.packedGroup 6 0x33c096803d0b4216a42d585a70b3605040be8da501d6028c689414389060e3409f8abd0726192a069c0cf0902034c0a1840d1579050e06785cd068505060a08142868713dc067428f8902103458b40d3819e158c32585cd01a604b60af8163070d034e7fb85cd16560cac1878a830afa2c1437c812d0df6034c147822b15c50a3e01e8ced0d920d0c13e828f16462a5473386650c861b6237dcb05044a2bba37ccb0515f61bdc1698aee8def16ac2cd86f88afb2a0c288850901520eb424184870dee09e4359857c8df3157413d457d89061f5c01e81650af91bde0188b2b008202a45778ecd03e23d9c591811b0c72191436cc481090a0c2c592836d06fe3cbc52846238902120c31146bf86523d42325c5cd157d188e2b88d528b230a3c2d84563819e0c9c2b18ac31fee0ed405d8481090a2df4185836d06fe291403d809d0c961afc1e485590e0e154a2b1c0cf076a13de240848502ca0c2c05483871ece2df428f836d02fa394427b43878a2212042808485070d148e2408485061513de5298a5108d6295a270c481081912362d085a9090604fc210438196520e4c58e431d8b721494246428b872e0e6458b42778b4216a4025804f0839090e07080fe842f01840318276819f033c58841e1809237ea067c0cf02de2a02092c56d09b9039e02480e6819f033c07685ab0b3609ec2ae8aed024a29b42408223180a2b7a092c0cf01da16ac2cd827b0aba2bb457c82d905a62aec0bf8b02819f033c0ae8b10813701ec04d40cf819e2aec0928643154a085c52681e109ee2bb20f0c0bf03c23b42067caa5042e293406781250c863b4c0f08aed0406035c12985731629085e0b28aa501ba049432c82431575033e07685a90b56121c242831d15be033c576821715760b5c581822314da01241c0828b006e02142b1802a85170e0410b831d15be033c57681e3008a0a2c0188a4d03c2148a1c0c0cf15da0c7456f821715760b5c5818223031629b210bc0cf15da049427086430c4607847688aa502a22c420f0c481090e085c6f28ad0819f033c2c88aba819f1b4453680cf149a01ec092831d15be1384022828b161a190c01881170aba2b4479781e10c7219441db80aa819f049432c80cf010e2a9406e80ef022e13dc55d40cf8a221404067838102b6059c5528abb0da7037412146d18196356a354c481090e07122c8c1691621138658680bb018203145368a4d09c22aea18ec1f91a390a2e191828a824b199409286a90b6104960928a910cca1c52145c48109060a2a092c125063a2bb2092c1251606164406186d08b232b7c0f1812516062b7c02280310902120c369863506461642369c1170da305ec55d428b9e0635f2092c12505162b7c1108f8b15d90c7658a820305162b7c022803109061c9c18e8b131e16079c587811b0c6a02cc3688b0d0ae60942368c0c501822aec311c16514990a2e56f862305161b4458185a10a12185c16281ca8da30a2c581822b032629b22c8c5911e062c4a311c27d0cca188a354c28f04fa188e76f8a908bd701140f38634863b120424183230b220c7458945918bd60cac2028b0a89c3144428085910c150c76102856f09c1090e08b80ee8287050c68941cb863a23140e5831d05a22c220eeca7f05b229f20e5c31d0902072c48389190d5212d46c387490e02345c0dc82430b56166c0ee827b02c2188a0eec56f03b91aa618e84830396243c24089070d5212e448b46a9863a072c48c81cb0d520c742408907048616ac2cd87348d93120c24381f703b1039e01c8487090a0234073802a8ac7064407541dd8ac62fe20e5c483090e0c740ee82d115ba072c51a8483063a121c0ee82d115ba12040e58a1f1ee6072c1324237846e27f2359c6b3162d090e121831d1cd22df2342c685066e0cd459146858d0a2cca363c481090a29e2359cb2b09422b8a330c36d061518b63168b408bd70cc419b8b0e848709b430d82428b63120c2438eae8487090c2f58648848716c4121463b949a294c1f68a3e8b63120424185b113d117ae09886610bd60c7428485011f1615da316caeb09422c82121c31d048604c479682ae848718b42f581f915d201141018af303fe2b5c0ef8b1316660cbc01a86a915120fb44478243042e18ec52c815915551aa60b78b388c5b09b42f5848709060c740ec8ae916662c4c54483ed0c591a464a488f3050e27ea330c4870902379430f86608d172d0458a848b15b119863308483063a121c10181d90bd612045a08b1515b22bac2458a1f0396241a2ccc599158d19862f5848116822c5456c8af509160904511462d93e2072c47945eb89060c7410384811c72138a2dfc34b05ea01cc13b44e586960d12091c5bd024512de28485010aee15ec148820709f50d161028276863b186c18e85bf16810c761a285eb096e1204241820709c613ec1a5831d1dae0594580431d840e13ec284850106390d162f58481090e0aac0e285eb04da17ac2df83450c36120c2cd862d09ca2d02316c48109060d0c7818b40868b17ac15585bf0902120c316861b16820d14271462d8c3617ac15585bf0c5a13ec5a0462d8a2214041c28b2d14b62c543168649966a2a2a316c36f130d18965228ab5042e2ac2304ca9f15420b6454d45eb8c1217ac30d82908c4705bc3544619953a2a7c10b8a428c2b0d2c13b42978322) (ReplayFast.packedGroup 6 0x2acc077865f1de505d6094805502ce1a3454341418252072c0ba816714e604a40e5817502ce02ec0a08b2482eb06a453180bb02e9072e09480370b5216ac0248387025905d60a08abe825b00dc243848503c104a609681410251050e1f68e5a828316842d48143083904a60968129016a03040d48abf14e216842d48181083504b609480bf016a03040d485a10b5604b455f8a7115de04bc2ed8141040605fc14f82ae828304a4060812d028202fc57785db15c62a5457d8281018206a455f80b514e201542d0817f02ea04045828f11154e19940e580e100fa18fc15f8138828304b409480c1017e2bbc05a8a710bb606a455f80b30b4216ac0a0807706960cf435981d702fe0a7c78541d78252030405f8aef0bb62b8c54a800d05e2144428083850902120c57d859d0502240446782fb11d505062ed8ae3009204bc54a800d0902120c24283210282355403c8afb0b3a07f4102828115a62cac359848b1201050600a80b0825b04a405f80b503ae04b453481150b4216a40c08420825b04a405a80b303ae04b408a80e714ea0d1c0278a610516167453586c914ce0a0414785a10b5216ac2d3859b028236940b18a72851f0034240803b051e1e0a145c0550166080c605868d14bd04b6185812d0bb6039c1458342825b0c2c073859d0d9204b41a1ca7514de1284533430b81ce0d1c2ed830b025a167400684810906298453a8a6714d60a043c489010f0a122c6b181fd14c90c2e10182510ae60a2c53b428f89162992145c2031dba37ba0ebc347025202fc05a81a90166298c55a81d707460f742b98ac883af04542d085a90841050e19d8eb0825304a45208a3f00aa1a32094c1a9148a058c52a41258cd61c52072c04d0d9235542ce405780aa015c0724115874203a624184851e75039e1a4862281cb03fc33486bb062102160ef81f103da0212067c48109060492045c0bd0116388478a4095864e33d2015c32b19e900360678f67019e3fdc2418487001a077c0158b3303ce075c572408d8902121c56d8b31159900ae006814303ce033c04686c7005602542388ae2812b00340ef8d1c810b120424381c5159d00360678481081a0034150812901ca0214529802b019e02343638b23018a1a140fc809506da039c5548edb1e29039e0ae808c810b00ac0d4802b001a033c04686c70d0a04540fc8143023e12042428085006218d4321830b019e02343638115005611c408f803d0b4216a41b6837f14a2039c7978a71009203a2042c02b08e20034067808d0d8e1a1408a81f9023e0a8424084851d8e0c2c04280e514a20db4138cf330c6903960188033005e039451f41f98146164454941438056033c04686c71d8904a6067808d0902121476340d981ba3bfa006c0cf011a003401586c709021214185837f1ddd02165418157154d00360158085019e0234363868509023b1406c8ec302522bf4006840d163100360f9802b017a00bc06780471cda191401786350cb21204242830b06da027400680ee825300ac067808d0d8e3b1405e802f0b42021401e85a908e22bec0f980e7022a2c5c73686450db22df4538806301d303a420e411589c2033a073c02b019e023436380bd1dd60a3c03e802f09021214736864509ed036601580bd005e0214067808d0d8e1204242830b081a0db40ab8eeb00fa027432280d91cda2c642388b1681b303640f98ee881cb291c1388a4881b307cc0f68afb04e22b4a046c0cf0b9a0232051c047008a2b8204ac523019d02366b0802a810b047c08e8afc8057033c042808d00562df404a815f0a71027e2b98620812b00f45be828b0a7100ae04280cf011a05440b38163009200f42898487090a050c015817903023654246408d810a028c067803d0a22144c539815102ce2df404a80630a3e042468940858146033c240848514c63c742e68ac706862ac40f68033009200f42418487157e0cd40468f671582036455a8345018e027c33b8f55151e039468980850c4a039c0fc8ed481cf38d4559409f81ce2a6c3228ac309021214763830b148a0db403e809e81b32afc240848501b203045228ec7158503661a18ab10bb62acc0468f671582039c5638abf066a07b40198049007a121c2428381148a021401580d901ca2a3c08a907704fa0a0455b81291f150e06559804515362b1c55f8335156207b40198481090a01f41c086350c8613de793830a87033d9c560812104da2ada046cac7157e0cd453d84f7148a03041c0808d0232046c55b9089158102361a18ab10bb62acc0228ac703da00cc01e8481090a18d4321808d1536198478a408d8bb62acc0248487090a0234074802b151e036483b828303162ae21c0cabf09ee29140608a7b158e0cd41a18ab103da00cc024803d0a1214042a985790c4a1db41c080e9151e043c24084850cc21cf21c0c76d148a29ec54d8ed10c8a18e408d838089ef01242428487007a021401585a90b5604241c3c14101d50e067b38ac0868b2adc56385dd06890d0e5638343156e17347b38ac10bba15741a2c5090a02154c2bc8234868712042438de48517121c2428049010a00ac2d485ab02f205d40754143809216a42d5814102f203aa096c5a10b5206040bc842081a714242408501090613741a2857a8147033c0698143019e2df41a08483071a04fc1458381090a1204031830b0152))))) (q (q (q (ReplayFast.packedGroup 6 0x14c40e2c4250d25032e50f8d870e9a18c43a48cf713e20aa44ce8d91052e08ec4534025871e1134228844f12760af408587e70fd21f942eb842d13a608c44e6800b04ba0bf40e8802d026612540cd80c9019601e405882ad01f2009414d80ab02e60a240e2822d089500b67d38d4d005a1d342c285f881970af412e87e70fca08c44e685d7019a032c7f389c11b0e1d243a68cf70c620a5c11d8882871f11340e942df99aa3c3a159c089014d07460e884d71ff9074e2eb85551f72146418f81d302160bdc22c842084630acc10785e90a4214fc12085fb0e921d043a68cf70db61bbc6728631046608c42b0847f1f4e0b7c16d80bb071e079c7d5429781520b6c11782a1038e0a5c14d435d8bda41fa177c35d05dd124601980350a4a124224dc5bb09363734681449d857e342c3a986970c5617e42c3873289331264415449b87c63eb224cc7f30ed214b401780331c461d24340821d041a0992248c5b90921125e0708138802b00542774147802a051a130c01504c10c6600a8318892b00547b14377802a0dda246c01520f1070600a81c0890b005480a447d802a3d3a23cc0151aa9116600a8da2887300546d243f3802a36821c3c0151a250e0600a8cec868b00546754079802a01e2190c5f1203d06c60d88b311bfe14c425842a98b7a0aa204ac04701290c4602386be856b17a415a4271808a09c2034c04700d100461ad80108127116c049400f821e003a183c3251e110bf62a6849685170fa4821427b88b20fca138c1af0c5108fe2e28e76847b002c39a422d8a66125210ac5ed1f7507862988f5c83970b0c7bc41bd806a3c12077c4511981005e00a834b040a358a007c0db01dd001e1b782fd0c8a0274003800f002d02560628094829b0dbc01d4141821e036c0328ebe825b047c08e85e28157002c13d406b810202dc32b864d0cda38b4227813a80d30cac01b4067805e09c2032c6530d7602ac007831080a304ac67f403d8b6616ec4ed403b817a3c5201cc03917fe0b4c5fe403985b2421201bc0331c4d00b634e8d4d0dd61d3421c801b89da17ea00cc5bb1b5e3e0a00bc03506de0cb46e24015802a005c3b04015802e1dc400a80170eba006200ac015007600f428e8e730259006600a85b3057a083c00b8039006e00b401d8d6b0c661d1c3a0874d00361b546728631047e08f415882550b1a096412d805105420b742f085e3066e047c67a86370c6a197433c864301de06f47698b44802f082c00a852d002e17a400c8065057a0b043d2877901aa11e46c3879d0e921d043d9902b1f761b6c7bd879b0f460a2c3d74065803208ec00a80650f4a167c150805104ba1de415187b280cb0064105823b002a14b400d8d6b1b0e204a00dc7410e9a339431882b105b6095415080508033006c15e8018803700ec01e800b1ce614c411d80150a5a1ebc29f81cb0e3a18ac2fd4019807600f4739853104760054296801900363efc680878b0e9a09743188b7300a1006e01d803d1ce614c46fb8014803300ec01e800b093612d411d80670029005e00a800b003600ec01e87b9057a01941b68777047600644118017093620fc25a80678a7e072c68a871d0b0e11f2032c01b0016019c032806900d61f441838d59003208ec3bb401980361ee415e801500320c840a04019802a006c3dc8f730f2d00563db8015108a05343fd401584ba014415e82a1002a0d1416d4015908a005415e8019002e206c2da87c90a4e078412e80510542083c35386a50d461b5434b81b31b760ac43ef882d0b1a32fa00ccd79002a1f24032806b10760f7c31083c30482313200acd7900160c1c40d801b10a208b441d8533068a08541c3854f0af217c400a80190ee60e04109851a870f00ec01e85f515e50e060058307103614a410583b5045a20ec4228037007a3f8c3ef847906be202c2f6844f1f761fec37a8d66842b002c183822d10760e042998037007a3f8c3ef881b0ada0e141a6835f10161dcc2f682150dd23f443fd4381803621440058307045a1c3441d434584761dca116c24110361564032806900d6211427382510c4208b21a1c15d18a90ce61678fea8293083c0a4422d898631620f0c47908f6206c19c882c839700ec01e8fd5093614747bf401b845a006c11d83430b86402c3ad863103961cb40f087908687006c422422d8ee6006e00d85210a76016c3cf87b30b760b142e18dce80b70b2c116401b868a0e1c1b68343002e0e043b2401780b6005c00a801b1f0d10762e185e2870f0e1c1a18764845b083c11643878686002c3de830707031fc42dc8d890f3d0d161a187f4867314c419c4343858a0d0c30787b28687170c19ec2c5103a3ffa19cc03b007a1262190c2a10b3d0c2e161824519663aaa183c03b007a14d424e42e18b963dba147ccb30c0d0a2e01b803d06be112477841e1854205020ebc0431b25072e16182a305b505d629085fa829b1e4410887b682830974028412d8a4a14b43b341298b6a0b8204cc5d90016097404c40eb809a012c2d685a3053d03a619c8306816706a409480b3151e059c54b40e5801a0bc432440b9873e03a2059c129035202cc0af816d158502ce09481a9016605340ad8ac281670504094803703520154059800d05e216a42d58481090e03ac096817514f6298c06d80bb01722afc55a83471662039c0728ab10b32) (q (ReplayFast.packedGroup 6 0x1782330c5b50bc1197e330865f08da11bc64846619826305c2358c0e899f07b4267465f992e11c465046239832328c2368ca88af71414286857a8afb119c2be86168c0f00341788ad915d61a2c77940d38a12140406985748bf72f3460c8be916ca03fe08880e10076357c07f45918b222fd22f6c34b068e15e22f3c327065a31e21d9c551076516f60068331064a2c7a11bc2371479135e26b8e1087eb0fd46d584f30ea6181a2d1c049009e0eaa2cbc3e319a5156e63182d518e514de6468e7d186d09860a28260844f1a7c7e840538bf613b42fc401b80a60afc2288289044e1d4c219862b0035146629990008a2b339427bc2bd056d135668c85f90e8234b4658872089631af41e444a78ea60a221f9c52506d1030606085591c3e1c1c21543c7998e112a0bac5211e7e05d2084c04b021206441f94245811e112a060c4a702d20302110cd99044208945ba40c1894e057406040c78a0614541c240c189c2129c0b88559048a0d2c17a8131078e3b3c06384b101820f0c26a436b99de331c1b580b0818f091417a813106960f1c76780c6878f40b4122424785ca0c9418a40c786da030606380c117ee2d3c05f83c68183091c33b82d916b203045ec40c78a6e0ffc06384d5078e13dc0cb82410b7913de01c851909ee2ee229bc0c709aa0f1c2378db489ef2d4c3468bd689ab2d845e28c11189a19845f144c38d6e0c521e3cb91169e2f543428bb48743113c3714247977219ec5a9424589c209142ac84d508ca0d1c25384a91d9e3c1c1ef837906da10ac0938131021a384479183b502ba197c1d082470b2e3ebc2d185210a6e17ea123cc5917a230745d680c3048d0916253816902e2156425386210bda13dc0b785e70062100c1e384050986031c08b84c308de31341228c9e89ef129c0b884e1094e17b40ae81690c4509160f8855b191239b4322824505ae3b4c637818709ed030633080c08cf72f5c060c55901c23ad4332864300760db477e83d7019a0e34060466181c23ad43328643048a3b4a311c4c309ee1984311811101c203fc33286430cf63b4a330c6230222038433080fe8d1b1c54330c3c30cc11a1638a8d5f1e29118e0708eb486c7049c76c40c19a722dda003c0c1000d04a62e281288487047c121427b86c6118a0e7c551039d098613d826085170d8c1454067817a019a079c2c101e5121600584848cf709146264679951a38a454c467785b22eea32fc4650cbe066a335c5d11fb519866af803a8ac7043c2b1419f8332100c0cf45978b2e3fd232fc465020a101484c842a894f138425342df96ca2ea45c38bcd05be1c522decc4d09e216f213fcc41177209fc61f45cd830e161601c8584897b11941d542478e2a00c433286690c86091c12282d91c12173219dc08106750f1e64e83c718ad123e43b828710cd117e25e8ecb13290e5e1cb848f08bd18a63148c308c97045c0888b8c8c6f02dc05e8b428c530a045e0460f8c1e3162312c59b0b5616a421c462397a22ee42ad8bc48c1f30ac2508c468beb0a0c1408c5a8bdb2d4c5b4855b16c1179e5cd8bad0ab62e9220bc41718b108ce12082328bcb2e4416c8b9e898733a45fb40a786ca0d6c2254087810e029a1c4c5010a220e2212fc25f015504666008ab7023229ea25ec4c3097a264a2cec5e50b02179a28cc5190b39168e33d8f8f1439036608b80d8818f031c06185a2818f168c06380bf169916662cc862506d1146616c82d7173907de02681f700f113be27785188bbb00c476441fd818a07f204dcb6101362e020a6cbd716a6053462245cd96ae00ac5aa45bd96ee39445a945a38b4602f40628b508b472d2c0608bf08b3b2e5416a8b968b2331442378c4a83fb02dc5c040f583fa080c055406981ea01a432e4585987e2fdc16a8c408afb05ec210402b808e00aa2b1c0430062395a2b0c36d08950b3616582cd1175154e4aa82bb11fd14fe1968f1687170e4c780838b060d027606086270c7219343228f0f076e02720f7c1ef0a7e07c40f18c2c8a7f07bc61381e7187907be0f281f303de30a229dcbef03ca2fea252c3e309490bf61f182fc82830e640a0411982323bfa278cb770726311a1cbc45f072e0e445bf4007865a001a231c55708c613c2185c2a3061514e6296820b0bd20d542a585390dde1ba43a48ce70b0a36b229cc58f0b063a92133c00b04cd14d66a682b6802b012400a43ad8a1614541d6452981a20d0478c452781b63ad2291c3e3038b16dc0e2451f88e22f8a246cf7d091914761ad855507590a56025804d052914667358c9c8a2738541e183bd123513de5eb8be30ab62fb2277c46f08da3252267c48b0662133a276c4ed0b0a10ca1b4c89b113a0da444f85c310de152424e436986d221ba190c3e706410da623384ee86330da418c44ef913a226c2d985f90e8233941ac874f10bd13862ac86208397072c7ad87410bf512c603a8dec8933080410380aa88ff0a8405544599f7220a2217c0b51da10e3e0608f148677038409d42fd845a11446ec4297845a1144801428988a208b430286070dd638620cec2d1033908c619d83a11e9508b622887591c1d032e15e82c6804b11341ac8024805b0af41184025804a114413285d90932113c4e38833089a0af451a8231005a28bc217800b04ba28cc2d985f90e8e1d0435a86d519ca0adc2c689f10196) (ReplayFast.packedGroup 6 0x2161ce83aa80e31acc27f4069812e18da02cc5c30b8d0036020809c800f00c429f400180d2000402c812f0b4214242d48f071be60ddc2be861a80030164000800d05e2001c0b28388800f01640b08001000e2ce40068b2f065e00d4543807107da046c04f80a114aa0dbc59280690ae62bc4042808d017e1a4c75c87f70851001e02c8161096a0004597800d0902120c54383ed0236028452a8069019e3b5c5928af106de001c4be81e91ba22612050c16500b300045618059042e013c2de804b0166013401f8001001a00d454b8ae716362ce408881e705ca12842618626811b000400682f10a8617da02cc001158606a402c800d1e0e37cc30a80a100f20ddc1a38b1b164a147402382e508062a5c08880a3008e00340008b39066200d417883b706de0c1c52a86b70c4e07c40f6808d15e206c456a40a3801a000459c8ac303520bc428084871bfe00341988001006a0bc42a18ad505fe07b46e140a1801a000430a8b39066200d42418487021a04ac0988127150e2bfc54b80db03e6075c13e828103b22b9a02cc00d05e2000402c836d014235ec59d8ac3165e06a408f846d166e02e458d80a307da2a1c17380f7070d028e000800d0c3206f42b981f115e1016605080a3000212045618b2f08da003402c842505f628946f58147140501660068001014235ec5618b2f08da2cdc05c8b1b05ca011c08f81a916760cc401a86190ae62bc40f880590d5e1a84180842909720c52051c001090612046bd8ac3165e11b459b80b91636011c08f81a9001a00d404f845f07da109454384cf04ea2b52050c0a100022ce2050c0010142033c59d40a1800235ea04fc48109063aea038c48309021374000800d165e2ce454383ed0c3101a659d80018002017c031842b04ee00060b781690a2200042d4843f0146157403480d30906121c13c8071013e1cb2038c00d006a2b245a08aeb0c0e06a427383310cea17aa034c0a30aba00040b880d302ba10e42ed8acd0b42142430b800d0c3601c45648b4115d601a40d48331008a039405040d389ca039c56240a382e2057400080a30b42186c30981090b4200042d485010a12034c05186210af205740b885a70c4a045421040d38146033c00085110b5210fc39640a3814605c406982908147000405185ab093213ea051cb3f165a11bc564400182de000437b80a3000205bc2ed80690aba039c05c800d05e21204241809f0d16192431689e08147028c0b3816302a20f1a051c001014605bc37b40a382ba05c4000816f0b4216ac10185db0872028c7858403053d028e00682f10a2214040ae817102de15ec122842d0e4e15dc2cd8eeb153501a606b834708f100060b78001014601a400080d90abe00042848501026218842f6842a81b305c40fc80a39be61aa2034c5bf000312dc35287350172162c0b881690e6215ec0ae800d006a120472086210c76112c1b683d307aa01a42af8c0503de028c02c86350d42190c39980d9158229140008a7a81b3162c006860917e607741f680d880d31cc42bd800d05e21204135859900d2077c56d8079055a16c239ac5090a0215e4310473394963c5455146a5896e033c396863b8a12390474f861a8b3701f435245779d8629ea25bc5090a0212dc2bb859a896f05a42418481096e13722cdc00d05e2192430c90348873080c2d085a90b56169c2cd8e4d1c6210e230cc48109061ea430c40d384d607e2038cd5b049601c406946198902120c3d543c78b42169c1e345f7890217dc1b443c7830205f43124119878e41ba06cc00d05e2037406c811889cf045c08e8a7e83f30034178848109cd02865648a8b01b22ab2034c00d006a07e42c586350c8601a405080670c3101a600682f1148e18ec51f8a4f00d22962398c1a9156a02fc522472d801a0bc4288850104891c9e7778a448d2700341788501090e07fc6ff458b8e4e00322bdca851dc9147659b8b2508de2b0a273c68b0b160da212fc48f116107560fa825f03a90d7e1af857a8693245c15d896e868b137434984e7068a0d2428e40e381c6097c109451f8a3e2f9a395cc2f0bea2ef220ac37d08291ca60fd908a8e4f0c941978b188deb176414d402b83ce00aa2e3c5c70de91c960ca85848e47114c22889b48e43218c439814911451b6636c8b628e3f286422789d08e3b39ec6778cc70af715ec6a7904a8deb171448743a58dea24ea058c0b104260e9238dc1e319e91c5e15e896e8e270b4463a471193ae084447b47078b663a821d9c049009e0eca1aec47b0a8a0d72381c23b0416086237fc7051c4a386c43d46fd854622d237dc9b50422236a19fc3ab067e1b8a37cc25d015508ce10782bd0465184630889ce8deb27444d9821111c91a6e6848e2489f31a6c27b41b399ca0af427c81b28ddf12d40dc8f308dd3361c680852d06d11b8e282850d0ae90e761ce905c816b02d478f46378c6e02d45b844ef805e33d432e8ef889b713bc26d451f8a3e2f5236ccb4f08e22d82277c4ef0d4d136e2778c1489b3136c26c80788d93131c17c831c8d8f2f542368bea8d7f141428685788d670f2c2a88f0d10291a9e60d846b18211a9606e8f351df115fe06e8f350da50cee19d857f1c591a7e06280c318911a4e03890728d1b002c74343f38a5a0fca044c51b0112038a342c929134a410446a467b8b66384a33bc5c31cfe))) (q (ReplayFast.packedGroup 6 0x31342378c57031a065c5eb8c4101c2005433280fd037a2d4c019c07d0576125c0198670802b315400a816d002a190c01a8b7706662fdc0038c4d08de315c0c680510299005632c803516ee0ccc5fb8007189a11bc62b818d17ae1b4c5cd4007806a2ddc003801502562e6c0138e291771009e1998bf7006a2ddc0c98c57004e00d45bb833317ee064c62b8007024e00547384035806a0d0c5eb403586f600d2022c269017100d6040833317ee2e6c06e80351772011432b806b0cda315c09c819505d901165cd83330da62fda01acb9b06662fdc08b80350cca196477c40358666118c5fb403386662fdc3338462804f11b46274009822238fa003c33301a20024627800717ae05dc0c78bf7001b11b462b4009801a10140048bb9000e2f5c01382a102ee052c13f8de91735002600683ff18ae01cc5fb846f023d001e6f980270542313c0038bb906662fdc2368070800f001c1b68c4f06662fdc004864300762d4c006808706fa3152004c33317ee19941214007801a009c0ef806f00ee0ccc5fb811d037a2d4c0038c5700662fdc05e802f00122ddc2378c4d07b20e3478786510c9e18e462a816f1cbe2e6c62280dd01e1001e01a800718a900d60de8b5306662fdc00681df0462064c6268bb9060e3ca2003c33317ee06f45a9802f004e047400682a100122ddc00382830e4a2ee2003cb77001205bc5cd8007071a0e7c72883c11899001e0ef806f00ee0f646268007066a311462c80e909a604fa019c2311ce1003601a80c917ae00cc62380270542077c039806f00ee06940de8b53001a2ddc0238c4d064e3ca40228bb8808f01dc030806f00e6077c0138c47006603245eb81bd16a631540068b77017a011c1ef818518b213640d78329064a313c1868c44835f02f4017811d19ea19747b5834a830b009c0d282a103be0cac2c2816f032206ba006c0bd005e0474006818518990036193800c830b011c1ec838d1c5a194431c8311030906f60b88c548193032462a411f9db23132064c0c9188e056c08f8034830b0c946278cff1889047e5a9818518ae063c08f41859772047c0c58b7707323c3c32886670a4e055c5cd411f834a034601382a10b09032601382a106661732038c72518ad01160c8858480673154019803586662fda019c03316a60db46238047004e077c0398077023a02f401a8c4d06f2311419281bd00ce2f5c0ab842b210d00d66238047064e019c73a8bd70c9a00d4787846f070e2dda01acc4709e20e441c34033988e009c1be837f189a31141998bf7023a03140228047065a00d40ef86270d6e3992013c07300de01dc61f838103fe081c6158c5906662fdc0688071004e313408f8c4700660db462a837f188a105c17282ff0d5a1adc1898045871a03242784033989a081c03881ff183e01bc03b8073070230ac62a81df02b62f5c019811702da2e6a019c0c500660114313864d1e020c6208fc33317ee009c043cc4d08de11c462b83ff189d009e0688077004e105462a4027987e0344013807706662fdc04384a918a904060a98bd6810f0e340ff8207188a01c460f803300de01dc03983811856011462c81df1a5e021c190860b17ae2ddc71686510d5618e41898111023e311c1bb8bb8804f14a43af8551004d01c662c833506620cac6268c45188e14a43af82e900e1034661f833317ee07fc60f803300de01dc0398381185601141038c5916a604040c281cd18ae06540c7819717722f5c5bb8283066e0cac0684283817a077c03780770c4e3ca4033864d189a0db4787838d07b107361998bf708da37cc62741af9772158c5cd418587122fda080c33317ee2d4c0ff8c1f006601bc03b8073070230ac0d7820718b2077c620832f16ee04045dc8193030a315c5eb846d189e0a0c0e68389822e0dec5cd42838656101462341cd865e2ddc05e8c2b008a189c033863d06da11bc16081cd189a08c4307410180de01dc0398381040e07fc60f8c2b06662fdc5a98c41017a316408882831be6313c77a866902010e1e0c68c5686f705bc62a4377880a313a1a5c16f17350cfe32d8ef8866705a462a432f845630aa190c0bd016e2d4c18cc60b16ed0c5609882f4860f0ccc19380d1989e0ffc623402795ee03441bd8341004d0c0605b8e2c804f039c298802685cf0f3c19f428596ce2d3c2368b6280f701ec14288d30132263400d89a4850b0a143a986971b0621ea03dc45108a626343978976801b01ec017800c85672dd41408b6c853f04b415382dc852314b46d68683043109e638384cc84ef012c6cd426b82de02aa065c20f0196160c2c3821509f1099e1f3831919dd091608e80668467083c6828d4d0e9a3892110c5c91199040e0818bca842f35b4219420382f6197a0fcc2211881019605d839300c907ce2d98ea283df37a45d541ed86961b8c1d441e98aa20eba0f3c8fd142e08444a941dd8a6213642ba41d98a5614944c44041805a010411941b18df624ba0a3c2411f6902c648e8983050e2322000c00101610456000868c8113000404441098002099a07bc0010641039e00082b28133000404c40e58002103a048c0010121036e0008f4881b300042b540d780021022069c00119e1033e000851a817300042d740b38a5a14ac43f40a39a122062050c5b30b7627ea04fc5c5054a13042f0409d8ba628d2046c5c309d5) (q (ReplayFast.packedGroup 6 0x3c4c69b828c80af038c0b5816f1f29014600180570576014406a807300ee1d3c6a68ce50e9a1a8c16d82a30e0a1c8203bc7ad1e260e9c234872f0e32135c18f8e110ada12f4246860b02fe06440c58f5308964132039c3a70f5a3c4c02b846900a2000c06a80730e1e1c6426b900d063e38440fa81b70ada12f424681911ea63c2c09580aa80e701cc6b88149146101ce0a488a480af015c03985b300060a8c0288f13057201dc040c69510d101de15182db1a4e32e2039c72f00ae17a43d68051000621cc49389510a5a0d4c1d38f1305721bfc079874904ca33dc387831f1c22071c2b6822f015212f202bc72f125221d43d6852f000625b46cf895306a603cc13290071c22256c25a8123128d014611d80510006015c439886919721d1c36a905f10d5015e02880030e9e35343a686fe80a308ec0018875115e084444640038f5a000c23480d50aae17c402b805106b60f2c2998d9108ba073c05789150526243478985d1063605fc0c58cc711fa01cc1c282f111e210342db842507c60fbc0e086df096a1ce466640738112151448a830f11e210940948069120a0fec739837f0cbd01462e8805708d2000c06a8efb05722454149890d11aa014448283f711e101462a2847b118614c42f7891511e2002c02880730b29014647883e107c60142039c00b11aa23c4244859304b62194749852f0476083c2f7867f0d121a647d384371ade086427e808106a209c202bc0d50aae173c02b80730a6213442558f1b095901ce06a800300ae245448288d511e23f34091405788d23aa2001c0d508d21eb400188b900e623a46c387470daa23bc2d982bd0a4a411c2c682550c6604cc107838d1d1e3c4c66388e700ee23ac70884d70e320c7c25a856d091a015c09580c880ef361c3a487090a4a151425c835d063a1ae425140738006035423487ad11de22e41c685d11e26401c47585c500ee239c0398cc707ce3a7203bc5b3057a083c7128749010e216a039c8ef0b6622e4107885b001601da02bc0570cc101c625c8dbb00af0a8411e40039e2617443d68071074e149423480d51cf21d1c35a80030ada0f2c70880570172332403981a704ca1c4415488ce80e7234c15488fa80af108c212827711a60aa424288fa800701c424483a71e2617443d6846901aa155c2f885a304f6000c211842501922304485820f0a8a0ad4242834d11f61694154840d11a614cc04740038a4a39e43a487010922122400180c51e0e37cc02b80cd1d5a092435f4057834a149473c87470daa38440418ea9096a15bc05381b50b22234c16c859c8007149473c874b0c5e1d1c35a84890b7611dc03983090006127c708808307720c7c25a82f5014e0f841fe85e7063a04bc1f882f317660494604400389120c246f98f0b0a4a39e43a5862f08ee168c1c681db019a029c06783ab0bce05fc0c5819117f614ec6018bb318122f4c08982f301c2015c00140cf86ce0fec03440cd8b4616941d783fb015e01a2039c5251cf21d1c35a85bb019201cc1d7817f03222ec420d83e11bd20fc2039c48906b60bac053807318fd0326041831f014e080c20c40c5891215641c681a50cbe029c2d283af019210340c5819108de03145e38be51902002417c82fb096219a2064c4890b4a0ebc206818b032231ec5ef8bc305f20bec021800902221994334864300762d7c06485330c15032606780891846122c649856f0e521a7c624871b186502e62dd844b07760f841f7807385f6234c0d388ce80e31eb406a8071118222f4212807311760f8c42a85310b7608ec266820b05221d1c0dc86b507de0bc473940738f5a14c406a8469118216ec2ab85f106ca01cc06782b90412215411d84cd05221d340dc863105b605141dd82a1088616b41354077847609e4377829080e303541078071057a38343a08ce505620954005807701ee23d203bc0d50f5a01c4706874119ca083c15e82b10b1a09542c987470daa1ad4298800b01ee071447d4073883e3c42038c20f0b760af42fc874119ca0ac42c685bb0bf21d1c36a86b50e920f8c3d680d5071a01c403b808706d216ec2fc87470daa1ad41f1853100e6218a043c54519ee14b47d0843706ba394203bc901121614c4039c00b038901c67089007096a3334481406fa0d217e2035c469212901a6005847d017101461dd88fc808f14ac2a385e908a635cc3a487410d9632c41cd8d2b0c0208a42c4902a806f1d3402940358496001a00ac01516f200d41368b6a806b012c5b6803504fa37a201ac01516f2017c03082ae806722ac0034015809a012c5b682b3002a37a45b5401582d62d0c017804f16fe017c0198069002a0cac1948b8b05ea2e0a00ac04d00962dd45b68113002a03840aa8b6e8067058c5c3402784a2001a00ac1e50502075a006c6551c59001e1998bf7006a2ddc0038c4f002a00345eb4015806a2ddc0198c4d019a0ccc5fb81bd16a602f400a863f0c86001c62780271772044402180e100fa00ec09c836d0462311c1948f690cd211b462b819707463d346208d4f06820aec62c8c45028600dc5cd8275183d00ce0038c4f066611c45fb400d831a003200ac02717720ccc5fb8665002a1c542318101173500561998bf716a619940038c4f004e2ee401a8b7708da315c0c6819717ae31040198008800f0ccc5fb80271772044401a8b77000e) (ReplayFast.packedGroup 6 0x15e18f80571ea500ce1258032810f141c04340b18b6a1112035c55900d5027604e8a30815f114434740a78ba2184a032c32700c9026e1718f9c81270b6400340298402124c0148e60810f143c0734085896a3cc203cc6d70e81014630f805080d310941fb802519c5018e2ec811480c3156401ac2410069017602e87bb0f7e2614016891c807f051401f405f828a024a02ec98100ba153c7f088c913062614119891c80bb261c4c2891d00b61484292897d1302017c3a982bf0bfe34844bf805d0016078202fc62b0dfe261202ec5d70161013e1068290809b013c4ef804d00ba2772027c9dd127a017c4ec854f009e276a02fc9dd127a1fac3f6802c80bb016c49e404f84663f84473404d93ba14b4442404b8dba1cdc0e240499ca210da002c00500d100fe0028266805700140ee4017800a005a013c0050929008e0028f8680430014445401f800a01e200ecbc9176a11c45e24015974e38a45e4400f99c21802002c015000a003c12e804d0096212404c86f5101a0a8425287fc802b001400780150b861ed400d80991011005600280150036068a00ac00f04ba0074770804d00960a6c1508015003e00140109023101100867b282dd0b66127471d84e90bc611b433d401f800a1ed42d98e3b003d00762ec800f801e00561628004801f003c02e8061003a00542b48252802b00142ff800f009a012400a856705a207e200ac0050bfe187400a8006803b007400285ff05a2008c010877a8047008c2e582571c5d008e3ca801b00b61e04290852b0f1a03943be402180be013402580610c360abc395401d803a0084109401f997a1e8200ac24104761dba002c0b90c360014007805d00c60e9c38683dc800b0054002805f003e0bd4651401f900a10944274005809e0134002853710690056429800f076a007c0118835002a21042908805047e213a00ac015001e213c40883b5100a112c21283cb07421fa2011c04f009a008c2688cca8047003c02e804d00c61c3c1ee401f802a2044429800f076a017c027804d0092018441385251b0e1d243a086db1a5a15843ea88051fa21fa422e8841098a20d42aa8345095d005600a8457002a0d94007805d00c60ecc4e183de802b003c02e806313860f62007c0a7001e0054013883d1082013c00f801d0042008c0248087079a0e5c26a845b100d005600780a70056175400a87da8057029c027804908ce0e5a00ac4690b45003e05380850136003c7a28049009e12f416287e8801f029c0428f45015e17a404d8085014e013c0268049001e1fa422e905d0faa0d34295884f0b6635cc00a8b07185e037c3a4400f813602142ac80a7009e008c0248063002a31bc6358327001e2e84064836d018a0c14634400f810a029c637804f18d60c9c024801501760134617804b177a02bc04d8559007e00c40a0810f001e31d432b865d0c9a1af40158cf51c5a0f2463b81e317b60db4295800718e619ec2b2843d019d032605d83c90d9a1b3c32686431c5a3cbc5ed815316b503161b78c7302da2d6a057c09b010a029c06287e30092013c1d680c90f2a0a542ec80ae81930134617804b177a017c030827d055e17d2062c2c1058a0324429409b809e029c0428049002a023c11580c4811f31bc1c98c6a8113082c1ae4085810a11340444085810e026c3f180850136214c05388491fd2023c3ca40c99fd21e52062c049002a013c0268c31072630d204dc04f014e01240428087019a1fa41cb80150096060c0c78c0d03fa116c40880c501920e4c5e28be308c61994321853902e2026a064c05f009e018c0648c88819b029c38640c988e20322047c049002a017c027806104fa0abc15180cc810f11942d14085814e021c15c845d0092013c04284b520ba0d9404740cf90121f146868d450c0a170422c408f811e21243fc88091bd61f12047c6e10b86023c3aa87530daa1b942ef80cf084a1f0468687ee819f1f34406873f0ff903262158c8a810f029c024801505720134025806100c6032469587570ea61c2406780d101aa038c40f80e907262f1461a82810f2a021c27180db105d03a6027804d009618a43618795010e20ba071c62b0b661ba206dc4b90d860e4c64f40d5819e0ae469587530c5621246c3881681a30ae469587550daa151c024801500be013c03080cd01a2212406a8829010e0aba06ac8170b7214942e486c10f69034615c85c301a216cc33b84b509fe08e414740d1809e013440f86611b7612d4665882e819f029c067884901aa023c06840d5809a012c15082a30f2a097437a40cf814e3a4415c8d2b0ea618ac0678829099a1daa068c5470092005402e804f0cee033425a8d5b09fd033e15c80a70092005402e8061019e092425a800704460dc2067c05d00c2092427f40cd98c20e4c62f40c985721f743f186e10ea618ac2668762818b012400a804f009632345e68c9b17d230641c98d388173119c04440af80be018415780eb0229029e04484670c35023e2d985b70ff90226027804b00be018c2158418810f013c026854d1eb1009e2ac805d00c2090401340838a5641ac73c407786aa161c2c9844f042d01ce2278ce680af384417a8e110e1e07ec0e9813102560752028c24b115a001a000c4690be201443d68d9101b602bc02b80510f5a11a46c880af0be2155c00881cf0a660e9c0008d5b0a32)))) (q (q (ReplayFast.packedGroup 6 0x18442a38453001d035646282d101e103060b4814504c2186c0e085f3076a3c1c1f38395198e141428680c101aa06848168090838310ec1ca41bf8c36021a0dec42508e906ee23384e10391066e1b5819a814f029c30d8c72836f30e463a822b171106d63e3849b0f85030e0a2844a817f02fc0618b4e836722cc4468897052e21f20d7c545007d04e62c6825b199a32f419882a71b5104ce106823b026606e43a686310e82339415882db04aa11fa00dc13900350316062801a81ab035400d4047808e006a015c02b0035069e38e801a83473ce400d41a18dc6006a0c8c1cf0035063e0e8801a83171c6400d41859a66006a011c023003505d60f0801a82db37f400d414d9fc6006a010c0210035036606c801a82973a4400d41499b22006a0a3cd2f0035050e2b8801a8283154400d413d8a9e006a097c533003504a6298801a824b0f5400d412187a2006a071c3cb0035033e1e9801a810f15d400d408189fe006a03cc451024901ce2db80e280a30974067404785ce011a024c517010d00ce16189328037014400d803300921eb44d6844f0a722222028c01b13ee02044a14049809200cc00d813d12850126024801b013223b2024c01b009900fe0248fa0803701e4019803f00e6006c0908a14803701cc03c803300360142039c0730c420ce2039c7ad007e00cc70687411a5a04a403988f8825300cc03c85bb00dd00fe0198079025200fc3d685bb1fca04bc09ec233046904be01988df025e2342094c07900a20206090803280f301e40a08129006616ec2fc87490d961b143d689350a9611841e2842d006617a409e8fe50ce602041eb85130c8e14ac1cd834f06e62c9c3a8842e80f3050401985bb129e1eb42fc80791269050601985bb0bf21d046588141028501ce1f1807311bd050e4a7896b08a2050a0a0c0330b7617e43a08cb1078a050a094c0330b7604a41e281410bf21d04658814399b225aa0a0c12908c21eb41e2814513860f5c2898be08253253c1f180330b7617e43a08d2d086a01cc22889350f5a25aa019c14312d204a450980330f5a0b3c4e5891302821d3a0a1c235028604a4509862102923fac63a8a3b08ca170c0a389ca82930af44b4414787b627d20a1c1291426050c22789ca828704a43d69053147504a60a2814708b6050c1f383bb1396270c4d083b707ae04a20a1c143028a051e310902082870f9c51d84530776272a0a0c69d0dd63f444fa413f87860ef44bc41398aa20f3c0f684da826714b402787030b0e145433e412f8a5606cc2fe40df885a113c22580de8253187464e412580a6129a01bc6ed006d03ce13080f3060600044408893077a14f40a3817481e7225401a823310d9037e0798c9a8147028c0df40af815e037a091cfe1116d04862a48117093a1d042c085f881971d3c065806f0d3a1bac276411f9a8e1c12058cd871b7e02c208ec1b9009d045e10782cb0a92180a029c6e50c56014a089c1e7009903a608980e9013222d2089c929123e017407488b5010224ac089844d08aa246c0e982650b920cf2089c91f00ba24a4040892b058a0fd2074c92701d2248449481a100b903a6493892910d214b40058081125616cc2e582c31b5a0c2c6918ff90e92249413284f50d02186c3ba40858b760172040c08104c2247a040c92908ce249c04285b30a9e137c45a86fd0101021649389250f5a246c49485b3022d019e30d895500ce23fc12b80e91436226481d804c80cf226411d8113141e097450c805112aa002c50d85b3099a1714027874703721b5403382a11b7617840428a0680cf286c2d984cd0e8e1b5404f8955041a14b43a4868104361c0402781b90b8a0144005880f015605840aa804d023a3cc450384b91b6636ec05886c9183a2fb40908066823b286c26687470daa416a089ca1b143216cc02681130bae01442a68955041a286c296800b101e001c6d6804f0e921d043a6868119ca18c410d8775140e06ec08e84ab1432103436482bd1f4e34ec64282450b3d04763808955041a12d41268cb507062642089c955041a286c296825d1c461d243a686810c6208640dc811304d503be706804c81cf039c0bd80ef18e5039e08581050c4606540738c72808f0f3c0f4403f88c20d6201ac035007e011c664885d023e216a023c859008e153c01f88650cd6407415c885510ba218c03b820f2072389201fc04710b600fc224811d10b9047e023811d823a0f8c43285bb06aa113c10b8864807f011c2e8803f0895011e433811f10ba1cbc42c8865008e16ec42d411f90b6219c22888651bb6170c4314035806a218208ec00110b1011e43280471386215a08bcd030e921b6c3658521089e0ef4752821f0b1e085201ac55909c200d443040338c3a00ca089c2a1057a0b6a087c46509b504062e28cbc81fb01f42bf40898a5e022207bc2d7000d01ee03d89a681e7325c3068c6c81e331c463a846d17fd03be15c8feb01d7042c46240e9859a154a073c2b9183212cc16a8f8b18c5039634b862b09ee161c2fc40e3884a41f200cc35307c616ec00c8d0102661d243a386c50d6a0dcc1ba83f0812302440cd40458016011206fc955089e24ea06dc7230e3d03561af844681a307bc5e740cf8dea033615582ad003d03262e480ee818b14cc1c2408f811e2dea05dc8c50e25015e232805681730b2412b85cb0395) (q (ReplayFast.packedGroup 6 0x186c007802902ae054c5b240298002186c007806d02b6014a007c00101f6069430d800f005205c40294029801a3fc2007c16f02d62d92006c02f02de0004007802f001a01cc30d802908b6112c1b6815d02e200c45a380ff171d00c672c87150cca00ec1bc803107da00745f3403b803a147a018c01d17b900a6000800f005e0034039861b1722116c72c87150896301c332836d06f20dfc32186d918223cbc1c78b71031a2f52007c001001a01cc30d800f1c522e42007c001005e116c1fc840107fe003430d802d089600ec018800f02e20194014805d021100a6022802900cb014c0ae8e2917462e945c78b93064e07ac79440539c522d1a022c02d025e0bbc1c280c706c20012007c0010c36116c20083f9007600c400683ff0846003c1398092801f0ed4226802d0346000423986f30c5603ec33c8063001e014c077403b862a04c401d4031800200bc22d844b06da003407d861b0c960ffc5cf8c5f0e2a1994321803100ea0114630841516b200747978bd9031a2de2022c7150cd219940328b79031a00745ec40318e2a19a435d86650cde00c467f842b05ea3b6462e832318ce31841728247012a12ec17f402f800200bc035800c8087186c60c402f800201cc30d802f183100ee76c802d00ba020408a8f8a805f05ac000861b04da00bc5c381970ab500be000861b001a05545b28001016e186c01781110086002c13a826d04d22cf45f48c2518c6034c06b80e103d6328c64683291e410036000861b001a00ec0c48b8d02ae2f3201dc001001a186c01d8b8d02de2f3201ec1a1018900ee00080730c36064c0ca803b01ce000401e861b032a05bc5d082d7000e042c0828f8b05aa2e7a01ec0010c3601cc5c880010c3601cc565841308160112006c00d00ee000430d819300e62dc40ca803d0216041416b82d5000e3e2c5bc40778002186c0068b6d032e2ef40398bb505ae0b540038bbb0002003430d86d116d9007632c86d2801b000430d800d031205745e6400d800202a4039861b001a066400e817101ce00ee2018198803b02a4039819f000201cc30d80a9033200740758bfe803b0004076807302e602a40cc861b003a2f6c16b8007021604147c582d517b10076000861b003a03ac5ad401d88b60004054861b02161044225836d0076394432288c5011e1ac46388c6b06f20ec4634400d800203b4039861b032a2ed45d7807702e62d240068bc9003a01ec22d844a80f70db41bc808b07da2efa006c0b7032a0ffc5e0800d178a0d1c03d400d87260c9c1c58e51001a2efc1b6809a80f737cc6de8f070492024c5dd407782e22f32039c16902c2000430d817d00df2f34036c00100d7186c7148ba880af05a4220403f80020bd483781be807b000430d8b7a806f33dc04481ae806b14ac0f94001805a04f47f0803704c2000401a8113007a27e44469013128d00f601e8211007e273c1138d82807b25b414c8938806b00dc48a80370002238c478802d04c223f47e88d2d0de2113c6b383bf06aa16dc21285970dce1ad403986ed0c62353436a87930f1e00d409e866b0572230c03f823b02720a9416d4037800200dc01e805711c226bc2dd806f126d015e016813d1fc100f601b802d04c204f401e803700ae00b409e806b04663f8446c406b806e015c2d9802d027a10941f1821100d638943a386b50cd60fc415c80ed026600d2035c3e3005a10942d9813d1c4a1d1c3a0874b09be1ad4696862f089a01cc1f884350e7e06f423986d303520cb4258865c80af00b409e892d0862048a01ec04d1fc206c201bc03d0b6600b4130813d0cd63f8415c8037009a109471287470e821ad436a8ce520be22ec15b859307e203b402b4037805a04f433582b91fc2119c2e8803d0b660d5422780371c4a1d046968ce7196e0f8413188b8806f00b409e866b0572113c03b8535006d00f60168261027a01ac7f0803d06aa113c03688ef0b760f8c10b406d84c2032c01ec03d00de23ea035c26112a225142278d3f0dd61d2c706406190ea06cc15f88b280bb140c285808680af03cc09987048083038c225403f806a0844457402d837601b403040138d8e2f9a001c013000626a423380e9007e04f426f802d134900fe0098003135201ac792813f12f203a415e826101be263a016c8d504220172001c0e90026000c4d3828711ae042c01f899d00ae25ec3e787d3005a063c0c58027008226440a2902308b6016e783819a8083000c00982bd134e16cc05982c6807f0af40018013134e0a1c46b85b3093e151402f89911c4a03943a0868719ca13dc43f8077007d000e02e85bb000601bc0744003808201742dd82610bf21d04696813d00063f844638fd11195010613080e9010a340c3a48cf700ba06d4020401381d20afc03d809d00b617fc04c805d0896186c00985bb013209740058ca9167a018c06983e1194610944c680c9133101ee04e801300ba028c02d85d901d217fc005809902ea01ec2e1867b1bb6076204ec44d00b61144229805d013a03c40e9809912e503c64ba872f1315027600980e90a82088202dc0e90026016c01a808505c1016e009852d00b603a2009c6850132263c07482bf045a1bac43e898f057e114413e87cb0f8e017422583e305fa3f441448433026e04d44bc875306ae1a5c03f8259002619a408584650205003e04e82370b92) (ReplayFast.packedGroup 6 0x240b7800504ba02ac0dc80011c4a1d34318874b0c5e1d0467287470daa1d24340817102d2005c00685b303be063c07a84990386001c0a3858507e602fc2f280030572006c2e28071002a0a7c019807506d236d4106870b0052087400ec4bf09dd006e05581b90b6600ec132803100ee01fc11e826f0b1a131c14f85dc803300b40048169001a119400d4015889a09742d985c500e200cc1b4801d037a32f415082d9023a02aa004c005001205845d4810b000a09f46f48bcc80130034002827d002a2d941c68c19017a00645e6811100422fa40b980b5001209b413a8b870cd2318c61280ad01260a747f7832300a100865e681551bd22ea200cc10b000900561c6816502d6056460c8ba917d21b4c32b864d0cc600245e680150c160c045c34015805a051c0c280e306b60294010812709910016016800d071a1194002816102ca05a403d804705be009c6f980e6800b0034232802d0002005c040852d0086019c006800519523064265846f08da038c0018019010d0016016800d0002005c0218e250e8e1b540a085b302ba05bc0b88085002a108c1fe8405024e101c702819105ee33fc14583b900ba000c015800500b2019401a812d035229745578a8d097e13042774015805a005200bc00d071a005c228802302c205940a7816917522d945f4807d01ba04ec33886730cce194c38a8f0f179a05e45c34023805a00042d9800d004606140018d730e921b142958017089a170c01f8c1909962cf4237812100822d941b98049069a13cc06c80f71b9d010601680010b6600340118185000635cc3a386d5002e00fc60c846d083a1134311801b1d9e306404b817305aa01bc0c38c72807f00b40068023030a1cbc225402b800216cc0018d730e9618bc23b8c150182112a014cc1d08da00d2011c01708a211342e1800d000212d40118003006a108c2368425084e00ac311806102ba05c40148b9117aa01f472e80dd1e6900ae0168001002e113400680230006170c25a803508da11ac0158143000e00fc228838d02d20b4c029402b8c821a9a011c02d028e05241028d24802f170c000801709d21a6c30040179bc2000200ac44b01c6136a000c00d0056010c2328017005a119400d8043000203e421584db0082188a000c02d0216176413e84650282010c000867901a2018c22883eb07d2285c0268425002a0fec6de819105ee008c00740178002044c228801680570034021802b00020e34022804b00a731cc0bb817b02fe2fa45e68b871ca6015419d404b80020afc4a9404588a232a40c182c518e5010e397800c807f16cc0468cb88003020c0008052802300b40c7816d1d2a052a000c02d0002116c085814500be408c0c7818b004e016a000c045001a000423281d2800300b4006803f00e6010c000806d00d2000c0a38185040a3ab427183171d31000601685c5001600340a0803f00e60f8c094804b08ca00040a381850022093a000c00301120002015c44b005a00ac071800c805702640b3802d035a06ac039800d028206440a6802b08190266232800c80f706040bf807b014d01860b786228003000403040678002019a04ac00101410246000825e811f00041a4408b80021c5a043c0010d2101660008058810b00040ce4083800208da040c001091d01ee00088c480ef0004419407580022092039c0010c3501b60008a2880d7000448b40658002243a02ec0010f31015e000896e80a700044fe4045800228f2021c001146900fe0008a1a807b0004458403b8002229a019c00112b900c60008a1e805f00044fd401d800227a2009c001111d003e12e86f9180a0a6a006c0010c3600340098ca90002003c006861b005a112c018800d001e030c22580010c36408c02b80d4801f004c007800d006600bc000861b06da025c016803b007a06ac082812b18362f3c5d587150cca057400e8bea807b0bd467f803c8077000430d8c9d194a136c0b1815117562fac08d838f067e1912017c0010066004c006861b005a049406783790076010c0d58163007e2f3c0bd8179005d010e000861b06f2010c5e7810b01a9010e000861b02de00fe5d58c871cb100ee000861b1be63c8c6de82491b6900ce000800d0c36004c654402f98ea2e2411281b703ee001a00bc0010175004e00080170026367406d8067089e274c4d98e25014210941f187470d6a1b541f8905f01da2394012849f0202382c05882a104aa27048028fc88027000400b800f001a186c016842d1ebe051480e80030062408c11b83a50d22020c178816902de301c009846d005d00c60a28cef0a1a14147af85f31e0e069c01f81ab0075005e000800d0c3600b40188f07006617cc7af8145203a33bc0d381190a0a14340d0803f002e00ee0828090806700042288d97009a38343a08117015d00c6000803b08a61144007800d0c36010c018846d084a00cc026902311b1010e000803b08a6036c81188e1017224da01dc4531b2e408c3084031994605a40b7815d182a004c017c0fd174d003e007802f006200040214031800200c4017861b16ca057c0374031800200bc30d803102ca2d92018c001005e003430d84cb06c6188a017c00f02e200a6000861b02d22d3a007c001001a186c0d2800f005205c45b38b49050a11bc0938ed916c100a6000800d034a186c31184cb068e3e045e6400f8002))) (q (ReplayFast.packedGroup 3 0x6400280cd001205bc12e80ab0372000471287490d02005c001801b0b8a00540168129000238943a386d50d6a002c00b800d0e5e019c2918012803738943a48681007600562968702800700b400c8005019a001c00f810d001205bc12e80ab0372000471287490d0205a400b800d0b660fcc27181850006005401d8265006201dc106804f047a09bc1f281f10bca131c2ee4015805a00340c2800300020fcc00c8005019a001c00f810d001205bc12e80ab037238943a5862f0e8233943a386d50e921a040b480170b661714038809f002a00cc03a8369041a013c1f2821d0bca00e463282b9005200743854007805a) (q (ReplayFast.packedGroup 2 0x4162807901de254408b8740800b00040018005001a019c0178095007a38343a4838d00ae022c099803702c205bc0aa816b004a042c6f585fa800b0004001805700d6023c12b8091023e01fa001c02d001a00240b4800302423c1c0874003803200240b78005019a001c00f80030bae0044083800e8007) (ReplayFast.packedGroup 0 0xe6003439780050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23017 : (runProg 6 (evenMask 217) (s23017,get4 s23017 0) p23017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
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
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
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
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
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
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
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
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h46 h48 h64 h78 h79 h87 h90 h94 h96 h106 h107 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u78 Z1532 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1543 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1545 78) 90) 94)
  have u43 := (R u107 Z2189 107)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23017 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4586 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1012 68),Z5824,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u107 Z2221 107),Z7461,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u1 Z186 1),(R Z5140 u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1349,Z6138,Z1349,Z1349⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7809,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3531⟩,⟨⟨(R (R Z518 u15 15) u43 43),Z5494,(R (R Z518 u15 15) u43 43),(R (R Z518 u15 15) u43 43)⟩,⟨Z1736,(R Z6530 u64 64),Z1736,Z1736⟩,(R u117 Z2738 117),Z3780⟩,⟨⟨(R u79 Z740 79),(R Z5668 u106 106),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1971,(R Z7026 u64 64),Z1971,Z1971⟩,(R u57 Z2914 57),Z4340⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4689,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1134 23),(R Z5858 u126 126),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨(R u107 Z2241 107),Z7541,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126)⟩,⟨⟨(R Z254 u14 14),(R Z5183 u86 86),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1394,Z6250,Z1394,Z1394⟩,⟨Z2623,(R Z7843 u46 46),Z2623,Z2623⟩,Z3613⟩,⟨⟨(R u4 Z566 4),(R Z5526 u93 93),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1814,(R Z6650 u64 64),Z1814,Z1814⟩,(R u53 Z2755 53),Z3829⟩,⟨⟨(R u79 Z756 79),(R Z5703 u126 126),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z2010,(R Z7144 u64 64),Z2010,Z2010⟩,(R u121 Z2936 121),(R (R Z4384 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4720,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u32 (R u23 Z1191 23) 32),Z5962,(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨Z2344,(R Z7659 u64 64),Z2344,Z2344⟩,Z3372⟩,⟨⟨(R u4 Z347 4),(R (R Z5428 u93 93) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 (R u23 Z1558 23) 32),Z6330,(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,Z2675,Z3671⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R Z5546 u93 93) u106 106),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u68 Z1857 68),(R Z6710 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2817 53),Z3873⟩,⟨⟨(R u90 Z899 90),Z5742,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u48 Z2041 48),(R Z7277 u64 64),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2999,(R Z4476 u106 106)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5098 u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6034,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u79 Z2443 79),(R Z7722 u64 64),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3420⟩,⟨⟨(R u1 Z398 1),(R Z5461 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u32 Z1631 32) u64 64),Z6422,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,Z2715,Z3729⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R (R Z5578 u93 93) u124 124),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨(R u117 Z1907 117),(R Z6873 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R Z2883 u64 64),(R (R Z4134 u86 86) u93 93)⟩,⟨⟨(R u4 Z973 4),(R Z5774 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2083,Z7385,Z2083,Z2083⟩,(R Z3074 u64 64),(R Z4547 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4640 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,Z5828,Z1023,Z1023⟩,⟨(R u107 Z2226 107),(R Z7470 u46 46),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3237⟩,⟨⟨(R u65 Z207 65),(R (R Z5153 u86 86) u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1367,Z6162,Z1367,Z1367⟩,⟨Z2560,(R Z7822 u64 64),Z2560,Z2560⟩,Z3539⟩,⟨⟨(R u107 (R u79 Z532 79) 107),Z5499,(R u107 (R u79 Z532 79) 107),(R u107 (R u79 Z532 79) 107)⟩,⟨(R Z1762 u106 106),(R Z6598 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2742 117),Z3789⟩,⟨⟨(R u79 Z744 79),Z5681,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1975,(R Z7035 u64 64),Z1975,Z1975⟩,(R u57 Z2920 57),Z4352⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4700 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u23 Z1143 23),(R Z5862 u126 126),(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨(R Z2266 u43 43),Z7576,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3325⟩,⟨⟨Z281,(R (R Z5187 u86 86) u124 124),Z281,Z281⟩,⟨(R Z1418 u26 26),Z6274,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2649,(R (R Z7850 u46 46) u64 64),Z2649,Z2649⟩,Z3619⟩,⟨⟨(R u68 Z586 68),(R (R Z5530 u93 93) u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u4 Z1827 4),Z6662,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2760 53),Z3835⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z5707 u126 126),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z2024,(R (R Z7169 u46 46) u64 64),Z2024,Z2024⟩,(R u121 Z2942 121),(R Z4402 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4724 u124 124) u126 126),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),Z5986,(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨(R u78 Z2383 78),Z7673,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3378⟩,⟨⟨(R u68 Z361 68),(R Z5444 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1566,(R Z6346 u64 64),Z1566,Z1566⟩,Z2681,Z3680⟩,⟨⟨(R u79 Z640 79),(R (R Z5550 u93 93) u106 106),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u68 Z1863 68),(R Z6763 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 (R u23 Z2821 23) 53),Z3877⟩,⟨⟨(R u23 Z922 23),(R Z5747 u124 124),(R u23 Z922 23),(R u23 Z922 23)⟩,⟨Z2053,(R Z7286 u64 64),Z2053,Z2053⟩,(R u57 Z3010 57),(R Z4506 u126 126)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5103 u86 86) u93 93),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z6054,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u79 Z2447 79),(R Z7775 u64 64),(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3427⟩,⟨⟨(R u65 Z424 65),(R Z5467 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1689 65),Z6442,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2721 53),Z3738⟩,⟨⟨(R u94 (R u78 Z694 78) 94),(R (R Z5582 u93 93) u126 126),(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨(R u117 Z1914 117),(R Z6883 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2895,(R Z4169 u86 86)⟩,⟨⟨(R u4 Z982 4),(R Z5778 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z7394 u46 46) u64 64),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u57 (R u53 Z3110 53) 57),Z4552⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4648,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1043 53),(R Z5832 u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u107 Z2233 107),(R Z7478 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3259⟩,⟨⟨(R u65 Z214 65),(R Z5166 u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1381,Z6202,Z1381,Z1381⟩,⟨Z2585,(R Z7833 u46 46),Z2585,Z2585⟩,Z3575⟩,⟨⟨(R u4 Z551 4),(R Z5503 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1787 u43 43),(R Z6614 u46 46),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u117 Z2747 117),Z3803⟩,⟨⟨(R u79 Z748 79),Z5686,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1982,(R Z7081 u64 64),Z1982,Z1982⟩,(R u57 Z2927 57),(R Z4362 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4705,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u23 Z1151 23),(R (R Z5866 u124 124) u126 126),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2310,(R Z7617 u64 64),Z2310,Z2310⟩,Z3339⟩,⟨⟨(R Z330 u87 87),(R (R Z5191 u86 86) u124 124),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R Z1469 u30 30),Z6294,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2663,Z3635⟩,⟨⟨(R u68 Z592 68),(R Z5536 u93 93),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1834 4),Z6678,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2780 117),Z3859⟩,⟨⟨(R u65 Z840 65),(R (R Z5715 u106 106) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2028,Z7197,Z2028,Z2028⟩,Z2946,(R Z4408 u93 93)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4730 u126 126),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R (R Z1233 u87 87) u96 96),Z6006,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u48 Z2404 48),(R Z7682 u46 46),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3385⟩,⟨⟨(R u68 Z373 68),Z5450,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u96 96),Z6370,(R (R (R Z1601 u87 87) u93 93) u96 96),(R (R (R Z1601 u87 87) u93 93) u96 96)⟩,Z2693,Z3691⟩,⟨⟨(R u78 Z682 78),(R (R Z5563 u93 93) u124 124),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u53 Z1877 53),Z6823,(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u117 Z2835 117),Z3881⟩,⟨⟨Z952,(R Z5751 u124 124),Z952,Z952⟩,⟨Z2066,(R Z7292 u64 64),Z2066,Z2066⟩,(R u121 (R u107 Z3037 107) 121),Z4510⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5110 u86 86) u93 93),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u90 Z1328 90),Z6078,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u48 Z2472 48),(R Z7790 u64 64),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3445⟩,⟨⟨(R Z462 u14 14),(R (R Z5471 u106 106) u126 126),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1712,(R Z6478 u46 46),Z1712,Z1712⟩,(R u53 Z2726 53),Z3758⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R (R Z5586 u93 93) u126 126),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨(R Z1945 u46 46),(R Z6945 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2904,(R (R Z4178 u86 86) u124 124)⟩,⟨⟨(R u4 Z989 4),(R Z5782 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2159 u46 46),Z7428,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 (R u117 Z3142 117) 121),(R Z4566 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4685 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1098 u30 30),(R Z5836 u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u107 Z2237 107),(R (R Z7485 u46 46) u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R (R Z3311 u112 112) u124 124) u126 126)⟩,⟨⟨Z238,(R Z5171 u86 86),Z238,Z238⟩,⟨Z1390,(R Z6232 u64 64),Z1390,Z1390⟩,⟨Z2609,(R Z7838 u46 46),Z2609,Z2609⟩,Z3593⟩,⟨⟨(R u4 Z560 4),(R Z5508 u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u107 Z1799 107),Z6634,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u117 Z2751 117),Z3823⟩,⟨⟨(R u79 Z752 79),(R Z5699 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1995,Z7115,Z1995,Z1995⟩,(R u121 Z2931 121),Z4367⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4712 u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1182,(R Z5870 u124 124),Z1182,Z1182⟩,⟨(R Z2320 u46 46),(R Z7631 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3353⟩,⟨⟨(R u4 Z340 4),(R (R Z5421 u93 93) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1553,Z6314,Z1553,Z1553⟩,Z2668,Z3644⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z5540 u93 93) u126 126),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u68 Z1848 68),(R Z6694 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2807 53),Z3863⟩,⟨⟨Z864,Z5731,Z864,Z864⟩,⟨Z2033,(R Z7237 u64 64),Z2033,Z2033⟩,(R u57 Z2951 57),(R Z4418 u93 93)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5091 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u57 Z1253 57),Z6022,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2439 107),(R Z7687 u64 64),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3413⟩,⟨⟨Z387,(R Z5454 u106 106),Z387,Z387⟩,⟨(R u32 Z1623 32),(R Z6398 u64 64),(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2704,Z3708⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R (R Z5574 u93 93) u124 124),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u53 Z1891 53),(R Z6838 u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,Z2859,Z3885⟩,⟨⟨Z967,(R Z5764 u106 106),Z967,Z967⟩,⟨(R Z2078 u112 112),(R Z7352 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 (R u107 Z3041 107) 121),Z4538⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5132 u86 86),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u90 Z1334 90),(R Z6100 u64 64),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7799 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3495⟩,⟨⟨(R u90 (R u78 Z478 78) 90),Z5484,(R u90 (R u78 Z478 78) 90),(R u90 (R u78 Z478 78) 90)⟩,⟨Z1726,Z6502,Z1726,Z1726⟩,(R u53 Z2732 53),Z3763⟩,⟨⟨(R u79 Z736 79),(R Z5661 u126 126),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1961,(R Z6991 u64 64),Z1961,Z1961⟩,Z2908,(R Z4314 u93 93)⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5786 u106 106) u124 124) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u107 Z2216 107),Z7439,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z4580 u106 106) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4587 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1013 68),(R Z5825 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u107 Z2222 107),(R Z7464 u46 46),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u1 Z193 1),(R Z5147 u86 86),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1358,Z6146,Z1358,Z1358⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7811 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3534⟩,⟨⟨(R (R Z519 u15 15) u43 43),(R Z5496 u124 124),(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,⟨Z1744,Z6570,Z1744,Z1744⟩,(R u117 Z2739 117),Z3782⟩,⟨⟨(R u79 Z741 79),(R (R Z5669 u106 106) u124 124),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1972,(R Z7030 u64 64),Z1972,Z1972⟩,(R u57 Z2916 57),Z4346⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4690,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1135 23),Z5859,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2242,Z7552,Z2242,Z2242⟩,Z3317⟩,⟨⟨(R u78 Z263 78),(R (R Z5184 u86 86) u124 124),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u32 Z1401 32),Z6258,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2634,(R (R Z7845 u46 46) u64 64),Z2634,Z2634⟩,Z3614⟩,⟨⟨(R u68 Z577 68),(R Z5527 u93 93),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1818,Z6654,Z1818,Z1818⟩,(R u53 Z2757 53),Z3830⟩,⟨⟨(R u79 Z757 79),Z5704,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2012,(R Z7157 u64 64),Z2012,Z2012⟩,(R u121 Z2937 121),(R Z4390 u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4721 u124 124) u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u32 Z1196 32),Z5966,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2345,Z7662,Z2345,Z2345⟩,Z3373⟩,⟨⟨(R u4 Z351 4),(R (R Z5429 u93 93) u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1560 32),(R Z6334 u46 46),(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2677,Z3672⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R Z5547 u93 93) u106 106),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u68 Z1859 68),(R Z6730 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2818 53),Z3874⟩,⟨⟨(R u90 Z905 90),Z5743,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u48 Z2044 48),Z7278,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u57 Z3000 57),Z4481⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5099 u86 86) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1276 121),Z6042,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2444 107),(R (R Z7729 u46 46) u64 64),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3422⟩,⟨⟨(R u1 Z404 1),(R Z5462 u126 126),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1659,Z6426,Z1659,Z1659⟩,(R Z2716 u124 124),Z3733⟩,⟨⟨(R u78 Z691 78),(R (R Z5579 u93 93) u126 126),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u117 Z1909 117),(R Z6877 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R Z2885 u64 64),(R Z4148 u86 86)⟩,⟨⟨(R u4 Z976 4),(R Z5775 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u57 Z2089 57),(R Z7387 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3075 u64 64),(R Z4548 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4642 u126 126),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R Z5829 u124 124),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨(R u107 Z2228 107),Z7472,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3244⟩,⟨⟨(R u65 Z208 65),(R (R (R Z5154 u86 86) u106 106) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1373,(R Z6166 u64 64),Z1373,Z1373⟩,⟨Z2576,(R Z7826 u64 64),Z2576,Z2576⟩,Z3540⟩,⟨⟨(R u107 (R u79 Z538 79) 107),(R Z5500 u124 124),(R u107 (R u79 Z538 79) 107),(R u107 (R u79 Z538 79) 107)⟩,⟨(R Z1763 u106 106),Z6602,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2743 117),Z3797⟩,⟨⟨(R u79 Z745 79),Z5682,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1976,(R Z7036 u64 64),Z1976,Z1976⟩,(R u57 Z2921 57),Z4354⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4701 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1146 23),(R Z5863 u124 124),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z7577 u64 64),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,Z3331⟩,⟨⟨(R Z303 u15 15),(R (R Z5188 u86 86) u126 126),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u90 Z1422 90),Z6286,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2660,(R (R Z7851 u46 46) u64 64),Z2660,Z2660⟩,Z3620⟩,⟨⟨(R u68 Z587 68),(R Z5531 u93 93),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1828 4),Z6666,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2761 53),Z3837⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z5711 u106 106),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z2025,(R Z7171 u64 64),Z2025,Z2025⟩,(R u121 Z2943 121),(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4725 u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R (R Z1230 u86 86) u87 87) u96 96),Z5994,(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),(R Z7674 u46 46),(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,Z3380⟩,⟨⟨(R u68 Z366 68),Z5446,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u23 Z1568 23),(R Z6348 u64 64),(R u23 Z1568 23),(R u23 Z1568 23)⟩,Z2689,Z3684⟩,⟨⟨(R u78 Z679 78),(R Z5560 u93 93),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u68 Z1864 68),Z6781,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 (R u23 Z2822 23) 53),Z3878⟩,⟨⟨(R u23 Z935 23),(R Z5748 u126 126),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z2059,(R Z7287 u46 46),Z2059,Z2059⟩,(R u57 Z3012 57),(R Z4507 u126 126)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z5105 u86 86) u93 93) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z6058,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u48 Z2459 48),(R Z7781 u64 64),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3430⟩,⟨⟨Z436,(R Z5468 u106 106),Z436,Z436⟩,⟨(R u65 Z1692 65),(R Z6446 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2722 53),Z3739⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R Z5583 u93 93),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R u117 Z1917 117),(R Z6900 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z2901,(R Z4172 u86 86)⟩,⟨⟨(R u4 Z984 4),(R Z5779 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7396 u64 64),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4557 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4682 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1070 u86 86) u87 87) u93 93),(R Z5833 u126 126),(R (R (R Z1070 u86 86) u87 87) u93 93),(R (R (R Z1070 u86 86) u87 87) u93 93)⟩,⟨(R u107 Z2234 107),(R Z7479 u46 46),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3260⟩,⟨⟨(R u65 Z218 65),(R Z5168 u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1384,Z6206,Z1384,Z1384⟩,⟨Z2602,Z7835,Z2602,Z2602⟩,Z3586⟩,⟨⟨(R u4 Z554 4),(R Z5504 u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1788,Z6622,Z1788,Z1788⟩,(R u117 Z2748 117),Z3805⟩,⟨⟨(R u79 Z749 79),Z5693,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1984,(R Z7094 u64 64),Z1984,Z1984⟩,(R u57 Z2928 57),(R Z4363 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4707,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u23 Z1153 23),(R Z5867 u124 124),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R Z2316 u46 46),Z7618,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3341⟩,⟨⟨Z334,(R (R Z5192 u86 86) u126 126),Z334,Z334⟩,⟨(R Z1470 u30 30),Z6298,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2665,Z3637⟩,⟨⟨Z599,(R Z5537 u93 93),Z599,Z599⟩,⟨(R u4 Z1836 4),Z6682,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2782 117),Z3860⟩,⟨⟨(R u65 Z843 65),(R Z5716 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2029,(R Z7198 u46 46),Z2029,Z2029⟩,(R u57 Z2947 57),(R (R Z4410 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4732 u126 126),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R (R Z1234 u86 86) u96 96),Z6010,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u48 Z2409 48),(R Z7683 u46 46),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3386⟩,⟨⟨(R u68 Z377 68),(R Z5451 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1611 32),Z6378,(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2696,Z3692⟩,⟨⟨(R u78 Z683 78),(R (R Z5564 u93 93) u126 126),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u53 Z1879 53),(R Z6828 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2843 117),Z3882⟩,⟨⟨Z958,(R Z5752 u126 126),Z958,Z958⟩,⟨Z2068,(R Z7303 u46 46),Z2068,Z2068⟩,(R u121 Z3038 121),Z4511⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z5112 u86 86) u93 93) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u90 Z1330 90),(R Z6086 u46 46),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R Z7793 u46 46) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,Z3446⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R Z5472 u106 106),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨Z1720,Z6486,Z1720,Z1720⟩,(R u53 Z2728 53),Z3759⟩,⟨⟨(R u78 Z700 78),Z5655,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1948 u46 46),(R Z6958 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2905,(R (R Z4182 u86 86) u126 126)⟩,⟨⟨(R u4 Z990 4),(R (R Z5783 u106 106) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2160,Z7429,Z2160,Z2160⟩,(R u121 (R u117 Z3148 117) 121),(R Z4569 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4686 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1100 u30 30),(R Z5837 u126 126),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u107 Z2238 107),(R Z7487 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126)⟩,⟨⟨(R Z249 u14 14),(R (R Z5180 u86 86) u124 124),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1391,Z6234,Z1391,Z1391⟩,⟨Z2610,(R (R Z7839 u46 46) u64 64),Z2610,Z2610⟩,Z3594⟩,⟨⟨(R u4 Z561 4),(R Z5521 u93 93),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u107 Z1802 107),(R Z6638 u46 46),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u117 Z2752 117),Z3826⟩,⟨⟨(R u79 Z753 79),(R Z5700 u126 126),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2001,(R Z7117 u64 64),Z2001,Z2001⟩,(R u121 Z2932 121),(R Z4374 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4714 u126 126),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R Z5871 u126 126),(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨Z2323,Z7638,Z2323,Z2323⟩,Z3355⟩,⟨⟨(R u4 Z341 4),(R Z5423 u93 93),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1554 32),Z6318,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2670,Z3645⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5541 u93 93),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u68 Z1851 68),(R (R Z6698 u46 46) u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2808 53),Z3864⟩,⟨⟨Z877,Z5739,Z877,Z877⟩,⟨(R u48 Z2035 48),(R Z7247 u64 64),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u57 Z2952 57),(R Z4473 u106 106)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z5092 u86 86) u106 106),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u57 Z1254 57),(R Z6026 u64 64),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u107 (R u79 Z2440 79) 107),(R Z7704 u64 64),(R u107 (R u79 Z2440 79) 107),(R u107 (R u79 Z2440 79) 107)⟩,Z3415⟩,⟨⟨(R u1 Z389 1),Z5456,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6402,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,Z2705,Z3710⟩,⟨⟨(R u78 Z687 78),(R (R Z5575 u93 93) u126 126),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u117 Z1900 117),(R Z6855 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2878,Z3886⟩,⟨⟨(R Z968 u87 87),(R (R Z5765 u106 106) u124 124),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R Z2080 u112 112),(R Z7369 u64 64),(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3060,Z4540⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5135 u86 86) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u90 Z1338 90),Z6110,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7803,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3498⟩,⟨⟨Z493,(R Z5485 u124 124),Z493,Z493⟩,⟨Z1729,Z6510,Z1729,Z1729⟩,(R u53 Z2735 53),Z3775⟩,⟨⟨(R u79 Z737 79),Z5662,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1963,(R Z7008 u64 64),Z1963,Z1963⟩,Z2909,(R Z4316 u93 93)⟩,⟨⟨(R u68 Z1006 68),(R (R Z5787 u106 106) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u107 Z2217 107),(R Z7440 u46 46),(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z4582 u106 106) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4588 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1015 68),(R Z5826 u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u107 Z2224 107),Z7466,(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z202 65),(R (R Z5149 u86 86) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1363,Z6150,Z1363,Z1363⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7814 u46 46) u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3536⟩,⟨⟨(R u107 (R u79 Z526 79) 107),(R Z5497 u126 126),(R u107 (R u79 Z526 79) 107),(R u107 (R u79 Z526 79) 107)⟩,⟨(R Z1760 u106 106),Z6578,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2740 117),Z3784⟩,⟨⟨(R u79 Z742 79),(R (R Z5670 u106 106) u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1973,(R Z7031 u46 46),Z1973,Z1973⟩,(R u57 Z2917 57),Z4350⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4691,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1137 23),(R (R Z5860 u124 124) u126 126),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨(R u48 Z2254 48),(R (R Z7563 u46 46) u64 64),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3319⟩,⟨⟨(R u78 Z269 78),(R (R Z5185 u86 86) u126 126),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u32 Z1412 32),Z6262,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2635,(R Z7847 u64 64),Z2635,Z2635⟩,Z3615⟩,⟨⟨(R u68 Z580 68),(R Z5528 u93 93),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u4 Z1822 4),(R Z6658 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2758 53),Z3831⟩,⟨⟨Z758,(R (R Z5705 u124 124) u126 126),Z758,Z758⟩,⟨Z2016,(R Z7162 u64 64),Z2016,Z2016⟩,(R u121 Z2938 121),(R Z4398 u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4722 u124 124) u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u32 Z1197 32),Z5970,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2346,(R Z7666 u64 64),Z2346,Z2346⟩,Z3375⟩,⟨⟨(R u4 Z352 4),(R Z5430 u93 93),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 (R u23 Z1562 23) 32),Z6338,(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,Z2678,Z3675⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R (R Z5548 u93 93) u106 106) u124 124),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u68 Z1860 68),Z6734,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 (R u23 Z2819 23) 53),Z3875⟩,⟨⟨(R Z913 u86 86),(R Z5745 u126 126),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u48 Z2045 48),(R Z7282 u64 64),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u57 Z3001 57),(R Z4504 u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5100 u86 86) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1277 121),Z6046,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 (R u79 Z2445 79) 107),(R Z7731 u64 64),(R u107 (R u79 Z2445 79) 107),(R u107 (R u79 Z2445 79) 107)⟩,Z3424⟩,⟨⟨(R u65 Z415 65),Z5463,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1663 1),Z6430,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2717 u124 124),Z3735⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R Z5580 u93 93),(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨(R u117 Z1911 117),(R (R Z6880 u46 46) u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2892,(R (R Z4150 u86 86) u106 106)⟩,⟨⟨(R u4 Z978 4),(R (R Z5776 u106 106) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u57 Z2093 57),Z7389,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R Z3077 u64 64),Z4549⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4644 u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1032 53),(R Z5830 u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u107 Z2230 107),(R Z7473 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3247⟩,⟨⟨(R u65 Z212 65),(R (R (R Z5155 u86 86) u106 106) u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1374,(R Z6168 u64 64),Z1374,Z1374⟩,⟨Z2581,(R (R Z7829 u46 46) u64 64),Z2581,Z2581⟩,Z3572⟩,⟨⟨Z546,(R Z5501 u126 126),Z546,Z546⟩,⟨(R Z1764 u106 106),Z6606,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u117 Z2744 117),Z3799⟩,⟨⟨(R u79 Z746 79),(R Z5684 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1977,(R Z7052 u64 64),Z1977,Z1977⟩,(R u57 Z2922 57),Z4356⟩⟩,⟨⟨⟨Z35,(R Z4702 u126 126),Z35,Z35⟩,⟨(R u23 Z1148 23),(R Z5864 u126 126),(R u23 Z1148 23),(R u23 Z1148 23)⟩,⟨Z2295,Z7586,Z2295,Z2295⟩,Z3335⟩,⟨⟨(R u79 Z316 79),(R Z5189 u86 86),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u90 Z1423 90),(R Z6290 u64 64),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2661,(R Z7852 u64 64),Z2661,Z2661⟩,Z3632⟩,⟨⟨(R u68 Z589 68),(R (R Z5532 u93 93) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u4 Z1831 4),(R Z6670 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2762 53),Z3854⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5713 u106 106),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z2026,(R Z7172 u64 64),Z2026,Z2026⟩,(R u121 Z2944 121),(R Z4404 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4727 u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1231 u86 86) u87 87),Z5998,(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨Z2401,(R Z7677 u64 64),Z2401,Z2401⟩,Z3382⟩,⟨⟨(R u68 Z367 68),Z5448,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u23 Z1571 23),Z6350,(R u23 Z1571 23),(R u23 Z1571 23)⟩,Z2691,Z3689⟩,⟨⟨(R u78 Z680 78),(R Z5561 u93 93),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1871,Z6787,Z1871,Z1871⟩,(R u117 Z2833 117),Z3879⟩,⟨⟨Z941,Z5749,Z941,Z941⟩,⟨Z2060,(R (R Z7289 u46 46) u64 64),Z2060,Z2060⟩,(R u57 Z3014 57),(R Z4508 u126 126)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5107 u86 86) u93 93),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z6070,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u48 Z2461 48),(R Z7783 u46 46),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3441⟩,⟨⟨Z440,(R Z5469 u106 106),Z440,Z440⟩,⟨(R u65 Z1694 65),Z6462,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2724 53),Z3741⟩,⟨⟨(R u78 Z696 78),(R (R (R Z5584 u93 93) u124 124) u126 126),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1924,(R Z6916 u64 64),Z1924,Z1924⟩,Z2902,(R Z4175 u86 86)⟩,⟨⟨(R u4 Z986 4),(R (R Z5780 u106 106) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2151,(R Z7397 u64 64),Z2151,Z2151⟩,(R u57 (R u53 Z3122 53) 57),(R Z4559 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4683 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1082,Z5834,Z1082,Z1082⟩,⟨(R u107 Z2235 107),(R Z7482 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3261⟩,⟨⟨Z225,(R (R Z5169 u86 86) u124 124),Z225,Z225⟩,⟨Z1388,Z6210,Z1388,Z1388⟩,⟨Z2607,(R Z7836 u64 64),Z2607,Z2607⟩,Z3589⟩,⟨⟨(R u4 Z555 4),(R (R Z5506 u124 124) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1789 u43 43),(R Z6626 u64 64),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u117 Z2749 117),Z3806⟩,⟨⟨(R u79 Z750 79),(R Z5695 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1985,Z7107,Z1985,Z1985⟩,(R u57 Z2929 57),(R Z4364 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4708,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u23 Z1154 23),(R Z5868 u126 126),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R Z2318 u46 46),(R Z7622 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3351⟩,⟨⟨(R u4 Z335 4),(R Z5419 u93 93),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1471 u30 30),Z6302,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2666,Z3641⟩,⟨⟨Z618,(R Z5538 u93 93),Z618,Z618⟩,⟨(R u4 Z1837 4),(R Z6686 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2785 117),Z3861⟩,⟨⟨(R u65 Z849 65),(R Z5729 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2030,(R Z7201 u64 64),Z2030,Z2030⟩,(R u57 Z2948 57),(R (R Z4412 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5088 u86 86) u93 93),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1235,(R Z6014 u46 46),Z1235,Z1235⟩,⟨Z2415,(R (R Z7684 u46 46) u64 64),Z2415,Z2415⟩,Z3390⟩,⟨⟨(R u68 Z378 68),(R Z5452 u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1612 32),(R Z6386 u46 46),(R u32 Z1612 32),(R u32 Z1612 32)⟩,Z2698,Z3696⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R Z5565 u93 93),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u53 Z1885 53),Z6832,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2844 117),Z3883⟩,⟨⟨(R Z964 u87 87),(R Z5762 u106 106),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2072,(R Z7306 u64 64),Z2072,Z2072⟩,(R u121 (R u107 Z3039 107) 121),Z4512⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z5113 u86 86) u93 93) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z6094,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R Z7795 u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,Z3489⟩,⟨⟨(R (R Z466 u14 14) u26 26),Z5482,(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨Z1723,(R Z6490 u64 64),Z1723,Z1723⟩,(R u53 Z2729 53),Z3761⟩,⟨⟨(R u79 Z733 79),Z5658,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R Z1949 u46 46),(R Z6970 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2906,(R Z4185 u86 86)⟩,⟨⟨(R u68 Z999 68),(R (R Z5784 u106 106) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2161 u46 46),(R Z7430 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R (R Z3179 u46 46) u64 64),(R Z4574 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4687 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1101 u30 30),(R Z5855 u126 126),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u107 Z2239 107),(R Z7488 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R (R Z3314 u96 96) u112 112) u126 126)⟩,⟨⟨(R Z250 u14 14),(R (R Z5181 u86 86) u126 126),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1392,Z6238,Z1392,Z1392⟩,⟨Z2611,(R Z7841 u64 64),Z2611,Z2611⟩,Z3595⟩,⟨⟨(R u4 Z563 4),(R (R Z5522 u93 93) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u107 Z1805 107),Z6642,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2753,Z3827⟩,⟨⟨(R u79 Z754 79),Z5701,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2005,Z7119,Z2005,Z2005⟩,(R u121 Z2933 121),(R Z4378 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4716 u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u32 (R u23 Z1187 23) 32),(R (R Z5872 u124 124) u126 126),(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨Z2325,Z7641,Z2325,Z2325⟩,Z3357⟩,⟨⟨(R u4 Z345 4),(R Z5425 u93 93),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 (R u23 Z1555 23) 32),Z6322,(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,Z2671,Z3647⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z5543 u93 93) u106 106),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u68 Z1853 68),(R (R Z6700 u46 46) u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2809 53),Z3866⟩,⟨⟨(R Z885 u26 26),(R Z5740 u124 124),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u48 Z2038 48),(R Z7264 u64 64),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u57 Z2954 57),(R Z4474 u106 106)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5094 u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z6028 u64 64),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2441,(R Z7711 u64 64),Z2441,Z2441⟩,Z3417⟩,⟨⟨(R u1 Z392 1),Z5458,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z6414,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,(R Z2713 u124 124),Z3712⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R Z5576 u93 93),(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨(R u117 Z1903 117),Z6858,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R Z2880 u64 64),(R Z3903 u86 86)⟩,⟨⟨(R Z969 u87 87),(R (R Z5766 u106 106) u126 126),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2081 u112 112),(R Z7376 u64 64),(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3072,(R Z4544 u124 124)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5136 u86 86) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1341,Z6122,Z1341,Z1341⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7807 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3527⟩,⟨⟨(R Z514 u15 15),(R Z5486 u126 126),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1734,Z6514,Z1734,Z1734⟩,(R u53 Z2736 53),Z3776⟩,⟨⟨(R u79 Z738 79),(R Z5666 u106 106),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1965,(R Z7015 u64 64),Z1965,Z1965⟩,Z2910,Z4324⟩,⟨⟨(R u68 Z1008 68),(R (R Z5788 u106 106) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u107 Z2219 107),(R Z7443 u64 64),(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R (R Z3183 u30 30) u46 46),(R (R Z4584 u106 106) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4636,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1016 68),Z5827,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u107 Z2225 107),(R Z7467 u64 64),(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z206 65),(R (R Z5151 u86 86) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1364,(R Z6154 u46 46),Z1364,Z1364⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7816 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3538⟩,⟨⟨(R u107 Z529 107),Z5498,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1761,(R Z6597 u64 64),Z1761,Z1761⟩,(R u117 Z2741 117),Z3787⟩,⟨⟨(R u79 Z743 79),(R Z5671 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1974,(R (R Z7033 u46 46) u64 64),Z1974,Z1974⟩,(R u57 Z2918 57),Z4351⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4692,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1141 23),(R Z5861 u124 124),(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨(R u48 Z2261 48),Z7567,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3323⟩,⟨⟨(R Z277 u86 86),(R Z5186 u86 86),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u32 Z1413 32),Z6270,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2639,(R Z7848 u64 64),Z2639,Z2639⟩,Z3616⟩,⟨⟨(R u68 Z581 68),(R (R Z5529 u93 93) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1825 4),Z6661,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2759 53),Z3833⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z5706 u124 124),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z2022,(R Z7166 u64 64),Z2022,Z2022⟩,(R u121 Z2939 121),(R Z4401 u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4723 u124 124) u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u32 Z1200 32),Z5974,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2347,(R Z7672 u64 64),Z2347,Z2347⟩,Z3376⟩,⟨⟨(R u4 Z353 4),Z5443,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u23 Z1564 23),Z6342,(R u23 Z1564 23),(R u23 Z1564 23)⟩,Z2680,Z3677⟩,⟨⟨(R u79 Z638 79),(R (R (R Z5549 u93 93) u106 106) u126 126),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u68 Z1862 68),(R Z6747 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2820 53),Z3876⟩,⟨⟨Z917,Z5746,Z917,Z917⟩,⟨(R u48 Z2050 48),Z7284,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u57 Z3003 57),(R Z4505 u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5101 u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z6050,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u107 (R u79 Z2446 79) 107),(R Z7732 u64 64),(R u107 (R u79 Z2446 79) 107),(R u107 (R u79 Z2446 79) 107)⟩,Z3425⟩,⟨⟨(R u65 Z418 65),(R Z5465 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1666 1),(R Z6434 u46 46),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2718 u124 124),Z3737⟩,⟨⟨(R u78 Z693 78),(R (R Z5581 u93 93) u124 124),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u117 Z1913 117),(R Z6882 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2893,(R Z4166 u86 86)⟩,⟨⟨(R u4 Z980 4),(R (R Z5777 u106 106) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7391 u64 64),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R Z3078 u64 64),Z4551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4647,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 (R u23 Z1038 23) 53),Z5831,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨(R u107 Z2232 107),(R Z7475 u46 46),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3258⟩,⟨⟨(R u65 Z213 65),(R (R Z5156 u86 86) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1375,Z6174,Z1375,Z1375⟩,⟨Z2582,(R Z7831 u64 64),Z2582,Z2582⟩,Z3574⟩,⟨⟨(R u4 Z548 4),Z5502,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1765,Z6610,Z1765,Z1765⟩,(R u117 Z2745 117),Z3801⟩,⟨⟨(R u79 Z747 79),(R Z5685 u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1981,(R Z7067 u64 64),Z1981,Z1981⟩,(R u57 Z2926 57),(R Z4361 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4704 u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u23 Z1150 23),Z5865,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2308,(R Z7604 u64 64),Z2308,Z2308⟩,Z3337⟩,⟨⟨(R u79 Z322 79),(R (R (R Z5190 u86 86) u124 124) u126 126),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z6292 u64 64),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,Z2662,Z3633⟩,⟨⟨(R u68 Z590 68),(R Z5534 u93 93),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u4 Z1833 4),(R Z6674 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2763 53),Z3858⟩,⟨⟨(R u1 Z814 1),(R (R Z5714 u106 106) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2027,(R Z7187 u64 64),Z2027,Z2027⟩,(R u121 Z2945 121),(R Z4406 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4728 u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R (R Z1232 u86 86) u87 87) u96 96),Z6002,(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨(R u48 Z2403 48),(R Z7681 u64 64),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3384⟩,⟨⟨(R u68 Z372 68),Z5449,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u79 Z1598 79),Z6354,(R u79 Z1598 79),(R u79 Z1598 79)⟩,Z2692,Z3690⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R Z5562 u93 93),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨(R u53 Z1874 53),(R Z6792 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2834 117),Z3880⟩,⟨⟨Z945,(R (R Z5750 u124 124) u126 126),Z945,Z945⟩,⟨Z2062,(R Z7291 u64 64),Z2062,Z2062⟩,(R u121 Z3036 121),Z4509⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5109 u86 86) u93 93),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z6074,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u48 Z2463 48),(R Z7786 u64 64),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3443⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z5470 u106 106) u124 124),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1706,Z6470,Z1706,Z1706⟩,(R u53 Z2725 53),Z3756⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R (R Z5585 u93 93) u124 124),(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨Z1937,(R Z6931 u64 64),Z1937,Z1937⟩,Z2903,(R Z4176 u86 86)⟩,⟨⟨(R u4 Z987 4),(R (R Z5781 u106 106) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2157 u46 46),(R Z7419 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4560 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4684 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,(R (R Z5835 u124 124) u126 126),Z1088,Z1088⟩,⟨(R u107 Z2236 107),(R Z7483 u46 46),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3263⟩,⟨⟨Z228,(R (R Z5170 u86 86) u126 126),Z228,Z228⟩,⟨Z1389,(R Z6218 u46 46),Z1389,Z1389⟩,⟨Z2608,(R Z7837 u46 46),Z2608,Z2608⟩,Z3591⟩,⟨⟨(R u4 Z557 4),(R Z5507 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u107 Z1796 107),Z6630,(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u117 Z2750 117),Z3808⟩,⟨⟨(R u79 Z751 79),Z5697,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1986,Z7109,Z1986,Z1986⟩,(R u121 Z2930 121),Z4366⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4710 u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u23 Z1155 23),(R (R Z5869 u124 124) u126 126),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z2319 u46 46),(R (R Z7629 u46 46) u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3352⟩,⟨⟨(R u4 Z339 4),(R Z5420 u93 93),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1473,Z6306,Z1473,Z1473⟩,Z2667,Z3642⟩,⟨⟨Z619,(R (R Z5539 u93 93) u124 124),Z619,Z619⟩,⟨(R u4 Z1838 4),(R Z6690 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2806,Z3862⟩,⟨⟨(R u65 Z851 65),(R Z5730 u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u48 Z2032 48),Z7235,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u57 Z2949 57),(R (R Z4414 u93 93) u126 126)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5090 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u57 Z1248 57),Z6018,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2438 107),(R Z7686 u64 64),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3412⟩,⟨⟨(R u68 Z379 68),Z5453,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1614 32),Z6394,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2699,Z3707⟩,⟨⟨(R u78 Z685 78),(R Z5573 u93 93),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u53 Z1888 53),Z6837,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2846 117),Z3884⟩,⟨⟨(R Z966 u87 87),(R Z5763 u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z2077 u112 112),(R Z7342 u64 64),(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u121 Z3040 121),Z4536⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5114 u86 86) u93 93),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z6098 u64 64),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z7796 u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,Z3491⟩,⟨⟨(R u90 (R u78 Z472 78) 90),Z5483,(R u90 (R u78 Z472 78) 90),(R u90 (R u78 Z472 78) 90)⟩,⟨Z1724,(R Z6492 u64 64),Z1724,Z1724⟩,(R u53 Z2731 53),Z3762⟩,⟨⟨(R u79 Z734 79),(R Z5660 u124 124),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1952,(R Z6981 u64 64),Z1952,Z1952⟩,Z2907,(R Z4186 u86 86)⟩,⟨⟨(R u68 Z1002 68),(R Z5785 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2162 u46 46),(R Z7433 u64 64),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R (R Z3180 u30 30) u64 64),(R (R Z4579 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4688 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1132 23),Z5856,(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨(R u107 Z2240 107),(R Z7511 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨Z251,(R Z5182 u86 86),Z251,Z251⟩,⟨Z1393,Z6246,Z1393,Z1393⟩,⟨Z2613,(R Z7842 u64 64),Z2613,Z2613⟩,Z3596⟩,⟨⟨(R u4 Z564 4),(R Z5524 u93 93),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u107 Z1808 107),Z6646,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u53 Z2754 53),Z3828⟩,⟨⟨(R u79 Z755 79),(R Z5702 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2008,(R Z7127 u64 64),Z2008,Z2008⟩,(R u121 Z2934 121),(R (R Z4382 u93 93) u106 106)⟩⟩,⟨⟨⟨Z88,Z4718,Z88,Z88⟩,⟨(R u32 (R u23 Z1190 23) 32),Z5958,(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨Z2342,(R Z7642 u64 64),Z2342,Z2342⟩,Z3359⟩,⟨⟨(R u4 Z346 4),(R Z5426 u93 93),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1557 32),Z6326,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2674,Z3651⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z5545 u93 93) u106 106),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u68 Z1854 68),(R Z6706 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 (R u23 Z2810 23) 53),Z3868⟩,⟨⟨(R Z888 u26 26),(R Z5741 u126 126),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u48 Z2039 48),(R Z7271 u64 64),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u121 (R u90 Z2981 90) 121),(R Z4475 u106 106)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5096 u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6030,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u79 Z2442 79),(R Z7717 u64 64),(R u79 Z2442 79),(R u79 Z2442 79)⟩,Z3418⟩,⟨⟨(R u1 Z395 1),Z5460,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6418,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R Z2714 u124 124),Z3713⟩,⟨⟨(R u78 Z689 78),(R Z5577 u93 93),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u117 Z1905 117),Z6869,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R Z2881 u64 64),(R Z3963 u124 124)⟩,⟨⟨Z970,(R Z5767 u106 106),Z970,Z970⟩,⟨(R Z2082 u112 112),Z7383,(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R Z3073 u64 64),(R Z4546 u126 126)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z5137 u86 86),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1347,Z6126,Z1347,Z1347⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7808 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3530⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z5487,(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨Z1735,(R Z6518 u46 46),Z1735,Z1735⟩,(R u117 Z2737 117),Z3778⟩,⟨⟨(R u79 Z739 79),(R Z5667 u106 106),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1968,(R Z7021 u64 64),Z1968,Z1968⟩,Z2911,Z4327⟩,⟨⟨(R u68 Z1010 68),Z5823,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u107 Z2220 107),(R Z7460 u64 64),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3211,(R Z4585 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23017 ok23017)
