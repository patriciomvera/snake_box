import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s36593 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3473791) (lf 140751985377368) (lf 286727)) (node (lf 1400995) (lf 119854821228590) (lf 1400995) (lf 1400995)) (node (lf 6107619411) (lf 123153356161102) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 6493929531958414721038) (lf 811059) (lf 811059))) (node (node (lf 9597722763) (lf 102263641718842) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740181) (lf 8412697181293080428596) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725987057755) (lf 8855464099248444571744) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 5903633724897170210836) (lf 2072701) (lf 2072701))) (node (node (lf 10182836929063844724740) (lf 1135024762768031830) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4094042145) (lf 8855446061760190873654) (lf 4094042145) (lf 4094042145)) (node (lf 128108474179749) (lf 124804636835862) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326247) (lf 1153030366324899862) (lf 3326247) (lf 3326247))) (node (node (lf 15100813465) (lf 1144052852273938439) (lf 15100813465) (lf 15100813465)) (node (lf 5167996995) (lf 1135009369001230394) (lf 5167996995) (lf 5167996995)) (node (lf 1663147) (lf 124807723647036) (lf 1663147) (lf 1663147)) (node (lf 3359067) (lf 1044923081460252704) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335443) (lf 123154362794030) (lf 114355383959612) (lf 1335443)) (node (lf 26941189349415) (lf 1144040757645852718) (lf 26941189349415) (lf 26941189349415)) (node (lf 12544308438262711205956) (lf 139646433427534) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 9224480056518695862450) (lf 828750301896114190) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187981) (lf 1144016568389681157) (lf 1187981) (lf 1187981)) (node (lf 105015777091763) (lf 8855473082258443518004) (lf 105015777091763) (lf 105015777091763)) (node (lf 794703) (lf 9372026978707803340900) (lf 794703) (lf 794703)) (node (lf 1153061709118619886) (lf 101165002620948) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 2214797335) (lf 1135026961925505114) (lf 2214797335) (lf 2214797335)) (node (lf 5167947843) (lf 8043699252721969889338) (lf 5167947843) (lf 5167947843)) (node (lf 1908841) (lf 1022431475360464928) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 101165405011994) (lf 3359031) (lf 3359031))) (node (node (lf 11342749859) (lf 963870381587218478) (lf 11342749859) (lf 11342749859)) (node (lf 51132458639373) (lf 8855401037858544992332) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484301) (lf 1022435875822960708) (lf 16980484301) (lf 16980484301)) (node (lf 3424613) (lf 101166210580518) (lf 3424613) (lf 3424613)))) (node (node (node (lf 319495) (lf 918833288956182580) (lf 127556100358236) (lf 319495)) (node (lf 7583703057) (lf 7896044232040197341236) (lf 7583703057) (lf 7583703057)) (node (lf 9076770979996205891734) (lf 1026938370838528086) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 855780695753490446) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 112159112495180) (lf 2214731789) (lf 2214731789)) (node (lf 833265998702641304) (lf 9371783759039157452854) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510321697) (lf 1022413881831981068) (lf 6510321697) (lf 6510321697)) (node (lf 3416479) (lf 1153049057888632852) (lf 3416479) (lf 3416479))) (node (node (lf 6107389979) (lf 1080989263955099748) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821732469624815622) (lf 1144016568389845050) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388457) (lf 1022435873809694758) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440961) (lf 855775199403229216) (lf 3440961) (lf 3440961))) (node (node (lf 88859811120682653817520134) (lf 1135009369000722478) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523106831) (lf 9371954907919625748556) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718439) (lf 140752723837016) (lf 17114718439) (lf 17114718439)) (node (lf 3408241) (lf 140750240481328) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1253509) (lf 837769595309211702) (lf 1153040265150922822) (lf 1253509)) (node (lf 12550856883) (lf 981883680853704756) (lf 12550856883) (lf 12550856883)) (node (lf 123159866687640) (lf 8486529214475047567450) (lf 123159866687640) (lf 123159866687640)) (node (lf 16577650871) (lf 882809990099271694) (lf 16577650871) (lf 16577650871))) (node (node (lf 7674638256168252850316) (lf 8926462030) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126004372998078634) (lf 1144014369366589494) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 140752589553824) (lf 140747018821646) (lf 140752589553824) (lf 140752589553824)) (node (lf 3162383) (lf 828759098526138390) (lf 3162383) (lf 3162383))) (node (node (lf 10335977612) (lf 1144040758250029158) (lf 10335977612) (lf 10335977612)) (node (lf 7047028805) (lf 8486511182484352008250) (lf 7047028805) (lf 7047028805)) (node (lf 811051) (lf 15235219516) (lf 811051) (lf 811051)) (node (lf 3457359) (lf 936836688792485920) (lf 3457359) (lf 3457359))) (node (node (lf 11342766245) (lf 126450682937390) (lf 11342766245) (lf 11342766245)) (node (lf 132505178579145) (lf 1008923970718318670) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419314385) (lf 101164465750028) (lf 141303419314385) (lf 141303419314385)) (node (lf 3449251) (lf 17181376572) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064484048942) (lf 107764890763324) (lf 77978150488493595035746308)) (node (lf 12550758539) (lf 1080987063388209198) (lf 12550758539) (lf 12550758539)) (node (lf 14698569923) (lf 1080989262411497550) (lf 14698569923) (lf 14698569923)) (node (lf 2056437) (lf 7231799294908138962958) (lf 2056437) (lf 2056437))) (node (node (lf 11476787339) (lf 981886982408585274) (lf 11476787339) (lf 11476787339)) (node (lf 134702322458773) (lf 9298140896832749518900) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321741) (lf 8855473106447699329120) (lf 6510321741) (lf 6510321741)) (node (lf 114852565098911132447113276) (lf 720657310414012436) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1237015) (lf 1008926172224684122) (lf 1237015) (lf 1237015)) (node (lf 21475229728) (lf 8486529194683838267446) (lf 21475229728) (lf 21475229728)) (node (lf 9003074083391570215076) (lf 1022413882771505178) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440943) (lf 1153040261929697302) (lf 3440943) (lf 3440943))) (node (node (lf 2617548835) (lf 963869282075574318) (lf 2617548835) (lf 2617548835)) (node (lf 6107521091) (lf 981896874993238092) (lf 6107521091) (lf 6107521091)) (node (lf 8389533805) (lf 15234465852) (lf 8389533805) (lf 8389533805)) (node (lf 3490139) (lf 936849888569327652) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1089541) (lf 126452897726510) (lf 127550328897596) (lf 1089541)) (node (lf 61026184060943) (lf 138546787581998) (lf 61026184060943) (lf 61026184060943)) (node (lf 1761367) (lf 8486484176279750525014) (lf 1761367) (lf 1761367)) (node (lf 991349) (lf 7305631307199385174030) (lf 991349) (lf 991349))) (node (node (lf 3154255887) (lf 112159246368844) (lf 3154255887) (lf 3154255887)) (node (lf 101717107859607) (lf 9298239976024551850036) (lf 101717107859607) (lf 101717107859607)) (node (lf 745559) (lf 9298240003512342544486) (lf 745559) (lf 745559)) (node (lf 1148555360443678910) (lf 972858889278554132) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 5972959257) (lf 1026943869403299936) (lf 5972959257) (lf 5972959257)) (node (lf 97926681079912863791333380) (lf 8855355991966666555450) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243913) (lf 140752723378208) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522871) (lf 140749837647898) (lf 3522871) (lf 3522871))) (node (node (lf 15369281699) (lf 1035927976698888238) (lf 15369281699) (lf 15369281699)) (node (lf 100344827939107644646129676) (lf 8265123241897275113548) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584211047) (lf 1022431477910601798) (lf 7584211047) (lf 7584211047)) (node (lf 3359079) (lf 104464745463846) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1368199) (lf 1008905281503756340) (lf 8560181070686570725444) (lf 1368199)) (node (lf 131953274978448) (lf 8855274923874838855732) (lf 131953274978448) (lf 131953274978448)) (node (lf 6510288983) (lf 1080981566367072342) (lf 6510288983) (lf 6510288983)) (node (lf 8121147447) (lf 104465953832974) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436088337) (lf 1144026464598868044) (lf 5436088337) (lf 5436088337)) (node (lf 101717040758936) (lf 8265060179407863906358) (lf 101717040758936) (lf 101717040758936)) (node (lf 53332555800657) (lf 124803965747212) (lf 53332555800657) (lf 53332555800657)) (node (lf 3178761) (lf 693636812161368086) (lf 3178761) (lf 3178761))) (node (node (lf 14698111115) (lf 1135032459349426276) (lf 14698111115) (lf 14698111115)) (node (lf 963880284776317062) (lf 8855401027962940342330) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1049465172316979368) (lf 140752723427366) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3359043) (lf 7969786161343779700768) (lf 3359043) (lf 3359043))) (node (node (lf 819747502366670982) (lf 981896874993221678) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 100949364581849158054887438) (lf 9298185946023162839116) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129856716849) (lf 140753059471464) (lf 62129856716849) (lf 62129856716849)) (node (lf 3506545) (lf 1153035865627951152) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1384593) (lf 981884783385329718) (lf 1153040265822011472) (lf 1384593)) (node (lf 12550824083) (lf 1080962874132250676) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 9371972930014716657754) (lf 1794139) (lf 1794139)) (node (lf 1693419988264583256) (lf 1044939576684904462) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10134659219) (lf 138547525812302) (lf 10134659219) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 8486466144289054965814) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 811075) (lf 124806918995988) (lf 811075) (lf 811075)) (node (lf 3162391) (lf 104465953898518) (lf 3162391) (lf 3162391))) (node (node (lf 270363) (lf 1135039056419192944) (lf 270363) (lf 270363)) (node (lf 13490512069) (lf 9371954898024021098554) (lf 13490512069) (lf 13490512069)) (node (lf 1958125) (lf 124807724597316) (lf 1958125) (lf 1958125)) (node (lf 3260753) (lf 882809991307231264) (lf 3260753) (lf 3260753))) (node (node (lf 11879653541) (lf 139646433083438) (lf 11879653541) (lf 11879653541)) (node (lf 132506252353681) (lf 117655797940302) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818464107210014928) (lf 140750240186380) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3219847) (lf 17181425848) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 112159246352430) (lf 127556100358204) (lf 1597573)) (node (lf 15906250893) (lf 1035953265466703918) (lf 15906250893) (lf 15906250893)) (node (lf 5973368853) (lf 1080990361923141710) (lf 5973368853) (lf 5973368853)) (node (lf 2023651) (lf 1153003977508569102) (lf 2023651) (lf 2023651))) (node (node (lf 7453250302387237781643) (lf 1026922978548154426) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002839869819446395028) (lf 8855446060660679245876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510305367) (lf 9372026976508780085344) (lf 6510305367) (lf 6510305367)) (node (lf 140754468946164) (lf 828759098391920660) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 84023517546404981246148614) (lf 1026940570868416602) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 13356277955) (lf 9371972910223507357750) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 124804905271322) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244337) (lf 855771900465643546) (lf 3244337) (lf 3244337))) (node (node (lf 11208532131) (lf 1035926877187244078) (lf 11208532131) (lf 11208532131)) (node (lf 14698504387) (lf 1080976068271784012) (lf 14698504387) (lf 14698504387)) (node (lf 8389501005) (lf 17180876860) (lf 8389501005) (lf 8389501005)) (node (lf 3277151) (lf 140749837729828) (lf 3277151) (lf 3277151)))) (node (node (node (lf 565253) (lf 9060679726) (lf 107764890959940) (lf 565253)) (node (lf 11142328842871013425166) (lf 8043600170231632674868) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 5839052823) (lf 9371927891819419615318) (lf 5839052823) (lf 5839052823)) (node (lf 8389566517) (lf 8560009904213916385294) (lf 8389566517) (lf 8389566517))) (node (node (lf 79174434898054) (lf 1008918475777507404) (lf 79174434898054) (lf 79174434898054)) (node (lf 7010591510958326464662) (lf 9372080995515052818484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8523538511) (lf 9372081023002843512934) (lf 8523538511) (lf 8523538511)) (node (lf 141304224686305) (lf 936853186030469140) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 14563877015) (lf 123154228772960) (lf 14563877015) (lf 14563877015)) (node (lf 8412634141899923931268) (lf 963872580610670650) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738633) (lf 1022425978070679588) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473723) (lf 140750240301082) (lf 3473723) (lf 3473723))) (node (node (lf 125906229469349) (lf 102259816349742) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912724033677) (lf 981896877006602316) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 1044959921408114758) (lf 8523735143) (lf 8523735143)) (node (lf 3539303) (lf 104465954111536) (lf 3539303) (lf 3539303)))) (node (node (node (lf 598033) (lf 1035926879402246196) (lf 1153040265016705092) (lf 598033)) (node (lf 3959873587) (lf 7896125296833490157620) (lf 3959873587) (lf 3959873587)) (node (lf 8120967257) (lf 1144031961552978006) (lf 8120967257) (lf 8120967257)) (node (lf 7986798679) (lf 972878684111962126) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456911) (lf 123151745400837) (lf 11879456911) (lf 11879456911)) (node (lf 33539064422427) (lf 9298077847537477845046) (lf 33539064422427) (lf 33539064422427)) (node (lf 12986944727638820388896) (lf 1022413881966198798) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3293449) (lf 720658407778156566) (lf 3293449) (lf 3293449))) (node (node (lf 10805797013) (lf 1144039658738401380) (lf 10805797013) (lf 10805797013)) (node (lf 1035945575395639430) (lf 8265123232001670463546) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 893027) (lf 1022435874480783408) (lf 893027) (lf 893027)) (node (lf 3227975) (lf 104465953980448) (lf 3227975) (lf 3227975))) (node (node (lf 1035927981061849222) (lf 1080976068271767598) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62128917192783) (lf 9371981929517390020684) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510795824) (lf 828743704692031500) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3424627) (lf 140749300269104) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1646761) (lf 100064618807350) (lf 140751984623704) (lf 1646761)) (node (lf 29140480991253) (lf 8043744285419708792884) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410684874907) (lf 9371981937213971415130) (lf 120410684874907) (lf 120410684874907)) (node (lf 1024123) (lf 1153030365788028942) (lf 1024123) (lf 1024123))) (node (node (lf 10403111059) (lf 1008923973201428566) (lf 10403111059) (lf 10403111059)) (node (lf 8389107765) (lf 8265123229802647207990) (lf 8389107765) (lf 8389107765)) (node (lf 1859747) (lf 1022435872601735188) (lf 1859747) (lf 1859747)) (node (lf 3195173) (lf 82469546590230) (lf 3195173) (lf 3195173))) (node (node (lf 1812127759) (lf 1144046255808168048) (lf 1812127759) (lf 1812127759)) (node (lf 14027399365) (lf 9298185936127558189114) (lf 14027399365) (lf 14027399365)) (node (lf 1958115) (lf 15235219548) (lf 1958115) (lf 1958115)) (node (lf 3424597) (lf 140750240350240) (lf 3424597) (lf 3424597))) (node (node (lf 15637815465) (lf 1080981565829988398) (lf 15637815465) (lf 15637815465)) (node (lf 1080987069898653840) (lf 1026940568519524430) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 9445818464106941382832) (lf 1153049057351761932) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3441021) (lf 140750643200068) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597575) (lf 119852807602181) (lf 107758314094652) (lf 1597575)) (node (lf 1062946280492531852) (lf 1144039658134208558) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 6241853461) (lf 131949449314382) (lf 6241853461) (lf 6241853461)) (node (lf 2056403) (lf 7969687072256372719630) (lf 2056403) (lf 2056403))) (node (node (lf 1207006482449645572) (lf 102263507845178) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1396180759362289702) (lf 8486529193584326639668) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6510272591) (lf 1035953266674679908) (lf 6510272591) (lf 6510272591)) (node (lf 1720444884832141422) (lf 104465953882132) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 963853893275631750) (lf 1080983764853276679) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 14161600707) (lf 1135007169977974838) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394278) (lf 124806919094304) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391797) (lf 1153012774407028762) (lf 3391797) (lf 3391797))) (node (node (lf 1351717) (lf 1144013269854748718) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 8043744298613848326220) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974509) (lf 127558584090728) (lf 1974509) (lf 1974509)) (node (lf 3490145) (lf 891802892347424804) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1613957) (lf 139646903238702) (lf 114361960726608) (lf 1613957)) (node (lf 3288719377) (lf 819754096281436212) (lf 3288719377) (lf 3288719377)) (node (lf 135804250415255) (lf 1008923972329013334) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549861) (lf 7305658328797149446158) (lf 16980549861) (lf 16980549861))) (node (node (lf 1140973581) (lf 1035940073407561804) (lf 1140973581) (lf 1140973581)) (node (lf 9076653869361651826838) (lf 8412553067204515938358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913288357932333449294) (lf 1144052852273938552) (lf 12913288357932333449294) (lf 12913288357932333449294)) (node (lf 141304291786976) (lf 1153029266679037972) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 12416458905) (lf 1144037459580928096) (lf 12416458905) (lf 12416458905)) (node (lf 1630279) (lf 1035930175722340410) (lf 1630279) (lf 1630279)) (node (lf 132506789404901) (lf 124807321796646) (lf 132506789404901) (lf 132506789404901)) (node (lf 3277117) (lf 828752502127362080) (lf 3277117) (lf 3277117))) (node (node (lf 30239724216359) (lf 1026922976333217838) (lf 30239724216359) (lf 30239724216359)) (node (lf 1062963875027697804) (lf 8486511192379956658252) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523735087) (lf 1044959922079203408) (lf 8523735087) (lf 8523735087)) (node (lf 3457387) (lf 1044936280431722544) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1253511) (lf 1135006071204577332) (lf 8560226107782356140102) (lf 1253511)) (node (lf 12282405043) (lf 918833288083767348) (lf 12282405043) (lf 12282405043)) (node (lf 123709622509769) (lf 8855446081551400173658) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114783959) (lf 104463134588942) (lf 17114783959) (lf 17114783959))) (node (node (lf 14026940557) (lf 131950321729614) (lf 14026940557) (lf 14026940557)) (node (lf 11585104750433446215706) (lf 1026920777310126134) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 141302345375905) (lf 124804099964942) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244301) (lf 720658409925640214) (lf 3244301) (lf 3244301))) (node (node (lf 87971266199692) (lf 1135033558995271782) (lf 87971266199692) (lf 87971266199692)) (node (lf 5973286983) (lf 981886981401952314) (lf 5973286983) (lf 5973286983)) (node (lf 909411) (lf 138000521199664) (lf 909411) (lf 909411)) (node (lf 3440973) (lf 101165807927328) (lf 3440973) (lf 3440973))) (node (node (lf 7046766631) (lf 117653516173358) (lf 7046766631) (lf 7046766631)) (node (lf 101553310987325458780586000) (lf 1135019264605880396) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303419363505) (lf 1153018271025725452) (lf 141303419363505) (lf 141303419363505)) (node (lf 3252619) (lf 114361557975100) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1812045835) (lf 918836587491065914) (lf 1812045835) (lf 1812045835)) (node (lf 11363716796102272647188) (lf 963869284357554228) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1126020317460381850) (lf 1135026961187274842) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2072827) (lf 1153035863346249742) (lf 2072827) (lf 2072827))) (node (node (lf 14161240211) (lf 1035945571099918422) (lf 14161240211) (lf 14161240211)) (node (lf 139650796044470) (lf 981884782378696758) (lf 139650796044470) (lf 139650796044470)) (node (lf 107598678076773038304280644) (lf 1022405086409916438) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326245) (lf 104463671722006) (lf 3326245) (lf 3326245))) (node (node (lf 1318945) (lf 139646433427463) (lf 1318945) (lf 1318945)) (node (lf 15638077641) (lf 9371981919621785370682) (lf 15638077641) (lf 15638077641)) (node (lf 1859787) (lf 17181376635) (lf 1859787) (lf 1859787)) (node (lf 3424599) (lf 936836689597956128) (lf 3424599) (lf 3424599))) (node (node (lf 3154468875) (lf 1008926169741606958) (lf 3154468875) (lf 3154468875)) (node (lf 712787) (lf 1135026961187029070) (lf 712787) (lf 712787)) (node (lf 958515) (lf 7674512145478718750734) (lf 958515) (lf 958515)) (node (lf 3359103) (lf 114361558073424) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 155659) (lf 3539327) (lf 127555697705052) (lf 155659)) (node (lf 1532075) (lf 1135026961187029038) (lf 1532075) (lf 1532075)) (node (lf 14698602707) (lf 1135030259721961550) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 828744804337893390) (lf 679987) (lf 679987))) (node (node (lf 10403029131) (lf 963872583764852794) (lf 10403029131) (lf 10403029131)) (node (lf 101716973625493) (lf 8486484157588052852788) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241869901) (lf 1026943868396666976) (lf 6241869901) (lf 6241869901)) (node (lf 14020088513050675347548) (lf 828744804740546580) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12147925139) (lf 1135024762902249558) (lf 12147925139) (lf 12147925139)) (node (lf 21475328048) (lf 1008906380142968886) (lf 21475328048) (lf 21475328048)) (node (lf 9003074085041039229124) (lf 1044959918186889238) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162411) (lf 1153035863883120662) (lf 3162411) (lf 3162411))) (node (node (lf 15100813457) (lf 1144052852877934716) (lf 15100813457) (lf 15100813457)) (node (lf 6107537483) (lf 1144016568390189114) (lf 6107537483) (lf 6107537483)) (node (lf 9224444023323630321834) (lf 118753900298300) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3391835) (lf 140748226527264) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597587) (lf 125353251864622) (lf 140751447654460) (lf 1597587)) (node (lf 26941189349391) (lf 131949449314350) (lf 26941189349391) (lf 26941189349391)) (node (lf 12544308438262711205908) (lf 1144052852273938510) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 2007157) (lf 720654009731645454) (lf 2007157) (lf 2007157))) (node (node (lf 13758505101) (lf 1144016568860000314) (lf 13758505101) (lf 13758505101)) (node (lf 105015777091751) (lf 1035926878395613236) (lf 105015777091751) (lf 105015777091751)) (node (lf 1040481) (lf 1135032458745413732) (lf 1040481) (lf 1040481)) (node (lf 9445881521099734106302) (lf 1044936278552674324) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 5972893719) (lf 1144034161046044762) (lf 5972893719) (lf 5972893719)) (node (lf 5167980613) (lf 8265060181606887161914) (lf 5167980613) (lf 5167980613)) (node (lf 62129454243941) (lf 1022435873407041568) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408183) (lf 104465953931290) (lf 3408183) (lf 3408183))) (node (node (lf 99517145063587) (lf 981884780365135918) (lf 99517145063587) (lf 99517145063587)) (node (lf 100344827939109294114947140) (lf 963882478497087564) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2072813) (lf 124807723843652) (lf 2072813) (lf 2072813)) (node (lf 3457381) (lf 1044936279760633894) (lf 3457381) (lf 3457381)))) (node (node (node (lf 581639) (lf 98964972617780) (lf 17181425756) (lf 581639)) (node (lf 11216124826914795094032) (lf 8043618184630142189620) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108004270018969750) (lf 8855473100950141190230) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8523817079) (lf 792711605917188110) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473613) (lf 112159246712908) (lf 3288473613) (lf 3288473613)) (node (lf 101717040857256) (lf 918834384776822838) (lf 101717040857256) (lf 101717040857256)) (node (lf 6510288977) (lf 1022424876948422668) (lf 6510288977) (lf 6510288977)) (node (lf 3514795) (lf 5903651740395191353366) (lf 3514795) (lf 3514795))) (node (node (lf 12550627475) (lf 125353252028516) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821735768226848774) (lf 8043744288718243676218) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1080992019110461640) (lf 124805710577702) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3473729) (lf 747685505248051232) (lf 3473729) (lf 3473729))) (node (node (lf 100616656707747) (lf 1144016568389681198) (lf 100616656707747) (lf 100616656707747)) (node (lf 5436465167) (lf 8486529206778466173004) (lf 5436465167) (lf 5436465167)) (node (lf 139654084813030) (lf 127558583386204) (lf 139654084813030) (lf 139654084813030)) (node (lf 3441009) (lf 882802290162434096) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1384581) (lf 918834388467810358) (lf 140750776664134) (lf 1384581)) (node (lf 12282388643) (lf 1008905279020580916) (lf 12282388643) (lf 12282388643)) (node (lf 119311374549144) (lf 8855464095949909688410) (lf 119311374549144) (lf 119311374549144)) (node (lf 66528440295513) (lf 891817189354029070) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1543675923) (lf 8053702663) (lf 1543675923) (lf 1543675923)) (node (lf 1126004372998078618) (lf 8043744286519220420662) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1153045214162190496) (lf 1022399588717477908) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3195157) (lf 792716003963699222) (lf 3195157) (lf 3195157))) (node (node (lf 10738630796) (lf 131950321795184) (lf 10738630796) (lf 10738630796)) (node (lf 5973352521) (lf 8855446063959214129210) (lf 5973352521) (lf 5973352521)) (node (lf 1007659) (lf 12349038652) (lf 1007659) (lf 1007659)) (node (lf 3178833) (lf 972865486348320800) (lf 3178833) (lf 3178833))) (node (node (lf 11879653543) (lf 131948912164910) (lf 11879653543) (lf 11879653543)) (node (lf 132506252353741) (lf 1026938369496236110) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419314353) (lf 1044936278015803404) (lf 141303419314353) (lf 141303419314353)) (node (lf 3473785) (lf 114361961480272) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138821) (lf 102263507337262) (lf 114361960628284) (lf 1138821)) (node (lf 11879669901) (lf 123153356161070) (lf 11879669901) (lf 11879669901)) (node (lf 14698569875) (lf 125352379449422) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 7969669057857863204878) (lf 2007267) (lf 2007267))) (node (node (lf 13624270987) (lf 1008908580038639674) (lf 13624270987) (lf 13624270987)) (node (lf 828761849185206420) (lf 9371927873127721943092) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8389402717) (lf 9298194964217533874272) (lf 8389402717) (lf 8389402717)) (node (lf 14020088509751603462204) (lf 855774099086278676) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 5838675991) (lf 1008926169741606919) (lf 5838675991) (lf 5838675991)) (node (lf 1597507) (lf 8855464076158700388406) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1022424877887946778) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 140747555438614) (lf 3457327) (lf 3457327))) (node (node (lf 2885984291) (lf 981883680853491758) (lf 2885984291) (lf 2885984291)) (node (lf 13758980291) (lf 1008918473160114252) (lf 13758980291) (lf 13758980291)) (node (lf 7584194637) (lf 127558583386172) (lf 7584194637) (lf 7584194637)) (node (lf 3539291) (lf 972878685588357156) (lf 3539291) (lf 3539291)))) (node (node (node (lf 106501) (lf 131950321729582) (lf 17180622908) (lf 106501)) (node (lf 25841409253391) (lf 139646433427502) (lf 25841409253391) (lf 25841409253391)) (node (lf 5973401671) (lf 8855419057754612645974) (lf 5973401671) (lf 5973401671)) (node (lf 8121131061) (lf 7674566188674247294990) (lf 8121131061) (lf 8121131061))) (node (node (lf 5301985295) (lf 963882479503720524) (lf 5301985295) (lf 5301985295)) (node (lf 105015642841239) (lf 9372026952319524274228) (lf 105015642841239) (lf 105015642841239)) (node (lf 8523571279) (lf 9372026979807314968678) (lf 8523571279) (lf 8523571279)) (node (lf 141304359002353) (lf 81370034962452) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10268893333) (lf 1035951068658057312) (lf 10268893333) (lf 10268893333)) (node (lf 125907571876035) (lf 918836586618650682) (lf 125907571876035) (lf 125907571876035)) (node (lf 66528037642341) (lf 1022408385884373028) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359035) (lf 84668569845786) (lf 3359035) (lf 3359035))) (node (node (lf 125906229436579) (lf 100063611633710) (lf 125906229436579) (lf 125906229436579)) (node (lf 100344827939109294114897932) (lf 8412697194487219961932) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523751535) (lf 972886377807675462) (lf 8523751535) (lf 8523751535)) (node (lf 3408231) (lf 1153030367398641702) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1630343) (lf 1008905281637974068) (lf 936856480807256132) (lf 1630343)) (node (lf 1466419) (lf 9297996781644673400884) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 9298239994716249522262) (lf 8120901719) (lf 8120901719)) (node (lf 8523800679) (lf 882806691564388366) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436219409) (lf 117656804573262) (lf 5436219409) (lf 5436219409)) (node (lf 101716906541208) (lf 8412634131997808754742) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332555800609) (lf 1022398488803180558) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211529) (lf 1153006177068728342) (lf 3211529) (lf 3211529))) (node (node (lf 14698373275) (lf 1135032458745249799) (lf 14698373275) (lf 14698373275)) (node (lf 1035937878814244998) (lf 963872582892437562) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1080992019110232232) (lf 140748629434406) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3195205) (lf 792721501521838112) (lf 3195205) (lf 3195205))) (node (node (lf 1035920284480454790) (lf 1008918473160097838) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1712209) (lf 9371972922318135263308) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 6493893502061884063756) (lf 62129454063665) (lf 62129454063665)) (node (lf 3539313) (lf 972874282710007856) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1646737) (lf 1026920779524898870) (lf 1044949469739319376) (lf 1646737)) (node (lf 1482805) (lf 98964100202548) (lf 1482805) (lf 1482805)) (node (lf 6241869907) (lf 8855473103149164445786) (lf 6241869907) (lf 6241869907)) (node (lf 13872496543863466164312) (lf 140750240202766) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10403094675) (lf 139646903238734) (lf 10403094675) (lf 10403094675)) (node (lf 4094124085) (lf 8855401025763917086774) (lf 4094124085) (lf 4094124085)) (node (lf 1876195) (lf 1022424877485293588) (lf 1876195) (lf 1876195)) (node (lf 3211543) (lf 101165136838678) (lf 3211543) (lf 3211543))) (node (node (lf 2214780943) (lf 1135039055815114759) (lf 2214780943) (lf 2214780943)) (node (lf 14027399367) (lf 8486529196882861523002) (lf 14027399367) (lf 14027399367)) (node (lf 1941731) (lf 118759604641880) (lf 1941731) (lf 1941731)) (node (lf 3342673) (lf 936853186835775520) (lf 3342673) (lf 3342673))) (node (node (lf 12416524453) (lf 981902372551442478) (lf 12416524453) (lf 12416524453)) (node (lf 1080987069898653896) (lf 1135024762163740750) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9445818464107210014896) (lf 1153029266142167052) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3375485) (lf 972885284000301124) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138823) (lf 8926117934) (lf 17181425724) (lf 1138823)) (node (lf 15906152589) (lf 1080989262411497518) (lf 15906152589) (lf 15906152589)) (node (lf 6241804357) (lf 126451891093582) (lf 6241804357) (lf 6241804357)) (node (lf 2023635) (lf 5903651735997144842254) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 1026922978682372154) (lf 1155085) (lf 1155085)) (node (lf 1098977826827436180) (lf 1008905280631341108) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510305359) (lf 1135030259722158176) (lf 6510305359) (lf 6510305359)) (node (lf 140754468946156) (lf 855780696156143636) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 118209782161559) (lf 1035947770123173978) (lf 118209782161559) (lf 118209782161559)) (node (lf 13624713411) (lf 9298194941127789690934) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 1022407286104293408) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309873) (lf 7969714100451206758426) (lf 3309873) (lf 3309873))) (node (node (lf 11476967587) (lf 1080962874132037678) (lf 11476967587) (lf 11476967587)) (node (lf 14698504331) (lf 112158239735884) (lf 14698504331) (lf 14698504331)) (node (lf 16175177957) (lf 17181925436) (lf 16175177957) (lf 16175177957)) (node (lf 3318163) (lf 104464611246116) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155205) (lf 138546786975749) (lf 140750643249220) (lf 1155205)) (node (lf 11142328842320922066958) (lf 8264961099116549947444) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 103367511405016791359471638) (lf 8412724221582542372950) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958565) (lf 1153009475066789902) (lf 958565) (lf 958565))) (node (node (lf 9664848006) (lf 1026932874152804428) (lf 9664848006) (lf 9664848006)) (node (lf 9076653869361651925158) (lf 7527109351664846848054) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 712783) (lf 1135039055815180400) (lf 712783) (lf 712783)) (node (lf 141304291885296) (lf 972881983049498644) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 10805780629) (lf 123154362990688) (lf 10805780629) (lf 10805780629)) (node (lf 1026930679425286276) (lf 981886979388588090) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738601) (lf 1022431475628900388) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506491) (lf 1153035864151556122) (lf 3506491) (lf 3506491))) (node (node (lf 15369412773) (lf 963872580610506798) (lf 15369412773) (lf 15369412773)) (node (lf 1062963875027697860) (lf 9298140910026889052236) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449927759) (lf 140752723689542) (lf 7449927759) (lf 7449927759)) (node (lf 3359083) (lf 936849889374634032) (lf 3359083) (lf 3359083)))) (node (node (node (lf 79791760605869320014184452) (lf 1080962875676033076) (lf 140750642446404) (lf 79791760605869320014184452)) (node (lf 3959840803) (lf 8043699249423435006004) (lf 3959840803) (lf 3959840803)) (node (lf 8120901705) (lf 9372081014206750490710) (lf 8120901705) (lf 8120901705)) (node (lf 7986798647) (lf 101164599967758) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940559) (lf 123154362794062) (lf 14026940559) (lf 14026940559)) (node (lf 32439015923739) (lf 9371864823832450269238) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345441489) (lf 124806918946830) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326217) (lf 855771900197208086) (lf 3326217) (lf 3326217))) (node (node (lf 10805797005) (lf 1080990363466727526) (lf 10805797005) (lf 10805797005)) (node (lf 1646665) (lf 8412697184591615311930) (lf 1646665) (lf 1646665)) (node (lf 1007725) (lf 96763667775536) (lf 1007725) (lf 1007725)) (node (lf 3293511) (lf 882806692772347936) (lf 3293511) (lf 3293511))) (node (node (lf 1384489) (lf 112158239719470) (lf 1384489) (lf 1384489)) (node (lf 62127843418185) (lf 1080976068808933452) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488242360368) (lf 7231790286609372577804) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3473779) (lf 1153049059767681072) (lf 3473779) (lf 3473779)))) (node (node (node (lf 7379454317793767374980) (lf 1135007170716205110) (lf 1153049062452035672) (lf 7379454317793767374980)) (node (lf 33538661720085) (lf 8265105214304626065460) (lf 33538661720085) (lf 33538661720085)) (node (lf 137453652033738) (lf 1080983765390327898) (lf 137453652033738) (lf 137453652033738)) (node (lf 1040507) (lf 7969930266636251168782) (lf 1040507) (lf 1040507))) (node (node (lf 12013723795) (lf 1008923973335646294) (lf 12013723795) (lf 12013723795)) (node (lf 1423205656064114740) (lf 8412697182392592056374) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1876069) (lf 124804502618132) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 140747555176470) (lf 3227941) (lf 3227941))) (node (node (lf 221207) (lf 138547391594616) (lf 221207) (lf 221207)) (node (lf 14564270277) (lf 9371972912422530613306) (lf 14564270277) (lf 14564270277)) (node (lf 2056431) (lf 12349038684) (lf 2056431) (lf 2056431)) (node (lf 3473749) (lf 882793494069411872) (lf 3473749) (lf 3473749))) (node (node (lf 15637881001) (lf 117655797940270) (lf 15637881001) (lf 15637881001)) (node (lf 1080987069898621072) (lf 1035947767908483150) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9445818463007429755056) (lf 5534689832924518449166) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3473789) (lf 936857586492899398) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204363) (lf 119855693643822) (lf 140750642249788) (lf 1204363)) (node (lf 129754184630412) (lf 1080990361923141678) (lf 129754184630412) (lf 129754184630412)) (node (lf 5973254165) (lf 1135039055815114830) (lf 5973254165) (lf 5973254165)) (node (lf 1859795) (lf 693632414114856974) (lf 1859795) (lf 1859795))) (node (node (lf 1207006482650996740) (lf 102263642062906) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 1396180759362289686) (lf 8855464075059188760628) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 8523620439) (lf 9298194966416557129828) (lf 8523620439) (lf 8523620439)) (node (lf 141304358953151) (lf 882806691967041556) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 963870386017198214) (lf 1080983766396960858) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 14161633475) (lf 9372080996614564446262) (lf 14161633475) (lf 14161633475)) (node (lf 8781695141208057757862) (lf 124805307662368) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424565) (lf 828759098794573850) (lf 3424565) (lf 3424565))) (node (node (lf 55528894308389) (lf 837769590141796398) (lf 55528894308389) (lf 55528894308389)) (node (lf 51132727140421) (lf 8265105227498765598796) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484325) (lf 17181925566) (lf 16980484325) (lf 16980484325)) (node (lf 3514795) (lf 792724800056721446) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 139647037456430) (lf 140751448555600) (lf 1105927)) (node (lf 7583703087) (lf 9371765743541136310324) (lf 7583703087) (lf 7583703087)) (node (lf 1108004270019068102) (lf 9298167937122211463254) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16980549813) (lf 747675609643401230) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214731791) (lf 1035940073541779532) (lf 2214731791) (lf 2214731791)) (node (lf 9076653868811560468630) (lf 8855274924974350483510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 1022395190134030348) (lf 1843297) (lf 1843297)) (node (lf 141304157569248) (lf 1153035863748902932) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 14563942553) (lf 1144037459715145824) (lf 14563942553) (lf 14563942553)) (node (lf 56630687948871) (lf 1080966172667134010) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404873) (lf 1022424878693253158) (lf 132506789404873) (lf 132506789404873)) (node (lf 3350935) (lf 7231862355198526914592) (lf 3350935) (lf 3350935))) (node (node (lf 56628540203047) (lf 1035930175722176558) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062962225558880396) (lf 8855446073854818779212) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449731119) (lf 140752723771472) (lf 7449731119) (lf 7449731119)) (node (lf 3539307) (lf 140749837828144) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1384583) (lf 1144013270325116980) (lf 1153035867104346182) (lf 1384583)) (node (lf 12550840499) (lf 9298077846437966217268) (lf 12550840499) (lf 12550840499)) (node (lf 123709622509721) (lf 1008926171352268890) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783927) (lf 882783596854083598) (lf 17114783927) (lf 17114783927))) (node (node (lf 11879587985) (lf 131948912164871) (lf 11879587985) (lf 11879587985)) (node (lf 94905178115550791936065562) (lf 1080963973643878454) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140752589619408) (lf 1044959917650018318) (lf 140752589619408) (lf 140752589619408)) (node (lf 3260685) (lf 8560009908611962896406) (lf 3260685) (lf 3260685))) (node (node (lf 87971266199692) (lf 1144040757645852677) (lf 87971266199692) (lf 87971266199692)) (node (lf 7047028807) (lf 9298140900131284402234) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 140752723509296) (lf 909387) (lf 909387)) (node (lf 3457357) (lf 1044936279357980704) (lf 3457357) (lf 3457357))) (node (node (lf 3288670245) (lf 119852807864366) (lf 3288670245) (lf 3288670245)) (node (lf 101553901350691461298454544) (lf 1144026463994839116) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507191877809) (lf 104465953816588) (lf 132507191877809) (lf 132507191877809)) (node (lf 3375481) (lf 118759604551740) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2885787659) (lf 918836587625283642) (lf 2885787659) (lf 2885787659)) (node (lf 93091568025196665124454420) (lf 9298122882434240004148) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1126020317460381850) (lf 1144034160576233562) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2089211) (lf 1153040261392826382) (lf 2089211) (lf 2089211))) (node (node (lf 7748434236364146507923) (lf 1080981567239487574) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139650796044470) (lf 9298140897932261146678) (lf 139650796044470) (lf 139650796044470)) (node (lf 107598678076773038304280612) (lf 1022424877619511318) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162407) (lf 1044939577221775382) (lf 3162407) (lf 3162407))) (node (node (lf 270361) (lf 139647037456504) (lf 270361) (lf 270361)) (node (lf 15638143177) (lf 1080966173204283450) (lf 15638143177) (lf 15638143177)) (node (lf 1859755) (lf 12751495228) (lf 1859755) (lf 1859755)) (node (lf 3211609) (lf 1153035864554209312) (lf 3211609) (lf 3211609))) (node (node (lf 3959775267) (lf 1026940568519524398) (lf 3959775267) (lf 3959775267)) (node (lf 745555) (lf 1144034160575987790) (lf 745555) (lf 745555)) (node (lf 974947) (lf 1153002877996924942) (lf 974947) (lf 974947)) (node (lf 3383707) (lf 140751448506448) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548875) (lf 9060073477) (lf 17181376604) (lf 548875)) (node (lf 1400971) (lf 1144034160575987758) (lf 1400971) (lf 1400971)) (node (lf 14430134467) (lf 1144037459110920270) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 675618013457858574) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13624254603) (lf 963872583899070522) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025317) (lf 8855419039062914973748) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389369947) (lf 9298185957018279116896) (lf 8389369947) (lf 8389369947)) (node (lf 14020088513050675347516) (lf 828747003763834900) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12147957909) (lf 1144031962157006934) (lf 12147957909) (lf 12147957909)) (node (lf 21475328032) (lf 9298167919530025418806) (lf 21475328032) (lf 21475328032)) (node (lf 9003074085041039229092) (lf 1022405086678351898) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359023) (lf 972859989058846742) (lf 3359023) (lf 3359023))) (node (node (lf 123156108083344) (lf 819754091852234798) (lf 123156108083344) (lf 123156108083344)) (node (lf 5167996939) (lf 9372080998813587701818) (lf 5167996939) (lf 5167996939)) (node (lf 1941613) (lf 124809065988156) (lf 1941613) (lf 1941613)) (node (lf 3440987) (lf 1153049058693939232) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597603) (lf 125353386082350) (lf 118753430536252) (lf 1597603)) (node (lf 26941189316623) (lf 1135039055815114798) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308438262308438036) (lf 8265123247394833252438) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 8389599349) (lf 855771899660337166) (lf 8389599349) (lf 8389599349))) (node (node (lf 1679501) (lf 1144016568389681159) (lf 1679501) (lf 1679501)) (node (lf 105015777091735) (lf 9298194940028278063156) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107619407) (lf 1144039658134372452) (lf 6107619407) (lf 6107619407)) (node (lf 1153061709118619838) (lf 140749837598740) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 2214797333) (lf 1144034161180262490) (lf 2214797333) (lf 2214797333)) (node (lf 6778593349) (lf 8412634134196832010298) (lf 6778593349) (lf 6778593349)) (node (lf 66527500755045) (lf 124805307924512) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424567) (lf 972878684917268506) (lf 3424567) (lf 3424567))) (node (node (lf 125905424130211) (lf 1008906378532012078) (lf 125905424130211) (lf 125905424130211)) (node (lf 100344827885064449117683724) (lf 9298122895628379537484) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941709) (lf 1044959921273897028) (lf 1941709) (lf 1941709)) (node (lf 3506533) (lf 140749837746214) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1171591) (lf 963869285229969460) (lf 140753059168360) (lf 1171591)) (node (lf 16174686377) (lf 8264979113515059462196) (lf 16174686377) (lf 16174686377)) (node (lf 1108003719927611542) (lf 1035945570093285462) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121147495) (lf 1153018271159943182) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957261) (lf 1135019265344110668) (lf 5435957261) (lf 5435957261)) (node (lf 101717040857240) (lf 7896125297933001785398) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510288929) (lf 1022431474018287628) (lf 6510288929) (lf 6510288929)) (node (lf 3547567) (lf 855768601662275606) (lf 3547567) (lf 3547567))) (node (node (lf 14698111123) (lf 125353386246244) (lf 14698111123) (lf 14698111123)) (node (lf 127008023060679) (lf 8265105217603160948794) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080992019110461608) (lf 1044959919260631078) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3522881) (lf 1153012774809681952) (lf 3522881) (lf 3522881))) (node (node (lf 127005875314855) (lf 112155421147182) (lf 127005875314855) (lf 127005875314855)) (node (lf 5302214671) (lf 8855464088253328293964) (lf 5302214671) (lf 5302214671)) (node (lf 1974385) (lf 17180680284) (lf 1974385) (lf 1974385)) (node (lf 3457393) (lf 1153029268558086192) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1646725) (lf 918834388602028086) (lf 1153049061244076102) (lf 1646725)) (node (lf 12282388627) (lf 1026919677798498356) (lf 12282388627) (lf 12282388627)) (node (lf 1008925627905540248) (lf 1026940569861783642) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543863466164312) (lf 936853185627815950) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3422724115) (lf 9060679758) (lf 3422724115) (lf 3422724115)) (node (lf 1126004372998013082) (lf 8265105215404137693238) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 827491) (lf 1022405086275698708) (lf 827491) (lf 827491)) (node (lf 3277077) (lf 1153018271696814102) (lf 3277077) (lf 3277077))) (node (node (lf 2214813719) (lf 131950456012912) (lf 2214813719) (lf 2214813719)) (node (lf 7047094345) (lf 1008908579166224442) (lf 7047094345) (lf 7047094345)) (node (lf 614443) (lf 12752191587) (lf 614443) (lf 614443)) (node (lf 3211601) (lf 87967104729120) (lf 3211601) (lf 3211601))) (node (node (lf 12416524455) (lf 8053702702) (lf 12416524455) (lf 12416524455)) (node (lf 123709085556881) (lf 1035945568885194830) (lf 123709085556881) (lf 123709085556881)) (node (lf 132506789224625) (lf 140749837533196) (lf 132506789224625) (lf 132506789224625)) (node (lf 3539321) (lf 118760007991384) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204357) (lf 102263641554990) (lf 118760007204924) (lf 1204357)) (node (lf 11476967565) (lf 1135030259721961518) (lf 11476967565) (lf 11476967565)) (node (lf 981902380672499858) (lf 1135032458745249870) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007251) (lf 675618015605342222) (lf 2007251) (lf 2007251))) (node (node (lf 11476885643) (lf 1008908577555300359) (lf 11476885643) (lf 11476885643)) (node (lf 1098979476296319140) (lf 8412724202890844700724) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725987057741) (lf 1080987063925211232) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609606975724) (lf 7231862348601457147924) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5838659603) (lf 1008926172358901850) (lf 5838659603) (lf 5838659603)) (node (lf 4765294659) (lf 1026920778652483638) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 1022431474957811738) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522863) (lf 1153049058022850582) (lf 3522863) (lf 3522863))) (node (node (lf 3422855203) (lf 1008905279020367918) (lf 3422855203) (lf 3422855203)) (node (lf 14698520779) (lf 1026932871938031692) (lf 14698520779) (lf 14698520779)) (node (lf 8389501029) (lf 17180680252) (lf 8389501029) (lf 8389501029)) (node (lf 3162463) (lf 101166076362788) (lf 3162463) (lf 3162463)))) (node (node (node (lf 172037) (lf 131950455947310) (lf 140753058463804) (lf 172037)) (node (lf 11142328842871013457958) (lf 1144052852273938478) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 5973401623) (lf 981902374564741206) (lf 5973401623) (lf 5973401623)) (node (lf 8389566565) (lf 7969714093854136991758) (lf 8389566565) (lf 8389566565))) (node (node (lf 81605370723237347941498886) (lf 981896877879017548) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015642742935) (lf 1135006070466347060) (lf 105015642742935) (lf 105015642742935)) (node (lf 745551) (lf 1135033558257041510) (lf 745551) (lf 745551)) (node (lf 141304359002337) (lf 140747420958740) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10805780631) (lf 1080987064797626464) (lf 10805780631) (lf 10805780631)) (node (lf 125907840311491) (lf 9298077849736501100602) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454227529) (lf 124806919127076) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391803) (lf 140747823611930) (lf 3391803) (lf 3391803))) (node (node (lf 12148088997) (lf 1135007169977434158) (lf 12148088997) (lf 12148088997)) (node (lf 114912724082885) (lf 8486484170782192386124) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211023) (lf 1022435875957178438) (lf 7584211023) (lf 7584211023)) (node (lf 3424615) (lf 140748629180454) (lf 3424615) (lf 3424615)))) (node (node (node (lf 204817) (lf 1026919680013271092) (lf 8560226106682844512324) (lf 204817)) (node (lf 3691421747) (lf 9371783757939645825076) (lf 3691421747) (lf 3691421747)) (node (lf 5973401625) (lf 9372026971011221946454) (lf 5973401625) (lf 5973401625)) (node (lf 8523800663) (lf 891813890819145742) (lf 8523800663) (lf 8523800663))) (node (node (lf 9731956877) (lf 119855693643854) (lf 9731956877) (lf 9731956877)) (node (lf 1531963) (lf 8855355989767643299894) (lf 1531963) (lf 1531963)) (node (lf 53332555735073) (lf 1022399588314824718) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227913) (lf 6493974572352735019030) (lf 3227913) (lf 3227913))) (node (node (lf 120409073868947) (lf 1135032459483644004) (lf 120409073868947) (lf 120409073868947)) (node (lf 8486466154191170060422) (lf 9298122885732774887482) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992018976014504) (lf 124806919225392) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3227973) (lf 1153018272367902752) (lf 3227973) (lf 3227973))) (node (node (lf 8486322021408760414342) (lf 1026932871938015278) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750412365) (lf 8855473095452583051340) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992464) (lf 828740406157099020) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3359091) (lf 1153040263674527792) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1384601) (lf 1080963975053443126) (lf 140751447752784) (lf 1384601)) (node (lf 33538661834789) (lf 1135006070466002996) (lf 33538661834789) (lf 33538661834789)) (node (lf 6241869851) (lf 1035947769116541018) (lf 6241869851) (lf 6241869851)) (node (lf 1693419988264484952) (lf 1153029266276384782) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12013707411) (lf 139647037456462) (lf 12013707411) (lf 12013707411)) (node (lf 8389107771) (lf 963870383869182006) (lf 8389107771) (lf 8389107771)) (node (lf 1892579) (lf 1022425976996937748) (lf 1892579) (lf 1892579)) (node (lf 3326231) (lf 140749837615126) (lf 3326231) (lf 3326231))) (node (node (lf 270359) (lf 1135039056553410672) (lf 270359) (lf 270359)) (node (lf 14564270279) (lf 8855464078357723643962) (lf 14564270279) (lf 14564270279)) (node (lf 1941707) (lf 118759604838488) (lf 1941707) (lf 1941707)) (node (lf 3375445) (lf 104464342810656) (lf 3375445) (lf 3375445))) (node (node (lf 15637749925) (lf 1008923970718318638) (lf 15637749925) (lf 15637749925)) (node (lf 1008921229187940496) (lf 1144031961552699470) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8892402629997261095088) (lf 1153035863212032012) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 3391869) (lf 107764488306756) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204359) (lf 5234868231) (lf 936856480001851452) (lf 1204359)) (node (lf 96768433094796) (lf 125352379449390) (lf 96768433094796) (lf 96768433094796)) (node (lf 6241804309) (lf 1135033558256894030) (lf 6241804309) (lf 6241804309)) (node (lf 2023603) (lf 828747003361181710) (lf 2023603) (lf 2023603))) (node (node (lf 1206973497100812292) (lf 1080966174076698682) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1098979476296204436) (lf 9298167918430513791028) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8523620443) (lf 1144037459111116896) (lf 8523620443) (lf 8523620443)) (node (lf 139105000128748) (lf 1153018271562596372) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 118209782145171) (lf 1080983764853276677) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161584323) (lf 9298239977124063477814) (lf 14161584323) (lf 14161584323)) (node (lf 128108608413863) (lf 1022408385615937568) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162419) (lf 720660608948895770) (lf 3162419) (lf 3162419))) (node (node (lf 12013838499) (lf 98964099989550) (lf 12013838499) (lf 12013838499)) (node (lf 981896882577490058) (lf 1135019264605536332) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16980517101) (lf 124807724646468) (lf 16980517101) (lf 16980517101)) (node (lf 3440993) (lf 140750240383012) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1220741) (lf 138547391594542) (lf 936857586895552582) (lf 1220741)) (node (lf 1450033) (lf 8412535051706494795828) (lf 1450033) (lf 1450033)) (node (lf 119311441748119) (lf 8486511197877514797142) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564533) (lf 8560027918612425900046) (lf 7852564533) (lf 7852564533))) (node (node (lf 9597698182) (lf 1026932874287022156) (lf 9597698182) (lf 9597698182)) (node (lf 9076653869361651925142) (lf 7896044233139708969014) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1040471) (lf 1144046255204139120) (lf 1040471) (lf 1040471)) (node (lf 141304291885280) (lf 104463537504276) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 12416393365) (lf 1135030260326170720) (lf 12416393365) (lf 12416393365)) (node (lf 1026932878448541828) (lf 1008908577555464250) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642313) (lf 1044959919126413348) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522875) (lf 140747823874074) (lf 3522875) (lf 3522875))) (node (node (lf 8412526037914533249156) (lf 981886979388424238) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 936861435992506508) (lf 9371927886321861476428) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449927727) (lf 1022435876628267088) (lf 7449927727) (lf 7449927727)) (node (lf 3391851) (lf 972878686393663536) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1106053) (lf 98964972961844) (lf 1153049061109858372) (lf 1106053)) (node (lf 3959840787) (lf 8265060178308352278580) (lf 3959840787) (lf 3959840787)) (node (lf 8120901657) (lf 8412724223781565628506) (lf 8120901657) (lf 8120901657)) (node (lf 7986667575) (lf 1044936278150021134) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805715085) (lf 126452897726542) (lf 10805715085) (lf 10805715085)) (node (lf 11585104750433446281258) (lf 963870381587415094) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 123709622460577) (lf 1022424877082640398) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178765) (lf 7231844335302459260950) (lf 3178765) (lf 3178765))) (node (node (lf 10403094669) (lf 126452763656294) (lf 10403094669) (lf 10403094669)) (node (lf 4899528773) (lf 8486484160886587736122) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 124806381666352) (lf 893003) (lf 893003)) (node (lf 3342663) (lf 936849888300892192) (lf 3342663) (lf 3342663))) (node (node (lf 2751782949) (lf 1135019264605519918) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192781) (lf 9298239989218691383372) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312604388730732592) (lf 828750301761896460) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3506547) (lf 12752191548) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1138699) (lf 1144014369836744758) (lf 140753058463836) (lf 1138699)) (node (lf 11363716799950764785700) (lf 8486466143189543338036) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 137453652033690) (lf 9298239996915272777818) (lf 137453652033690) (lf 137453652033690)) (node (lf 1007707) (lf 936826793993306126) (lf 1007707) (lf 1007707))) (node (node (lf 14161207443) (lf 1026938371710943318) (lf 14161207443) (lf 14161207443)) (node (lf 140200551866551) (lf 8486484158687564480566) (lf 140200551866551) (lf 140200551866551)) (node (lf 59930430971941) (lf 1044959918052671508) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260709) (lf 882809990636142614) (lf 3260709) (lf 3260709))) (node (node (lf 221199) (lf 138547525812344) (lf 221199) (lf 221199)) (node (lf 15638012101) (lf 8855473085556978401338) (lf 15638012101) (lf 15638012101)) (node (lf 1958091) (lf 17181376611) (lf 1958091) (lf 1958091)) (node (lf 3490133) (lf 7674737335355692335136) (lf 3490133) (lf 3490133))) (node (node (lf 1400875) (lf 1135024762163740718) (lf 1400875) (lf 1400875)) (node (lf 8855446076609772716176) (lf 1080983764853276750) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974965) (lf 5903624714399380570126) (lf 974965) (lf 974965)) (node (lf 3506557) (lf 108863999934534) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335435) (lf 119852807602183) (lf 140750776483900) (lf 1335435)) (node (lf 129753781928076) (lf 126451891093550) (lf 129753781928076) (lf 129753781928076)) (node (lf 7852499013) (lf 1144046255204073550) (lf 7852499013) (lf 7852499013)) (node (lf 1859763) (lf 1153006176531857422) (lf 1859763) (lf 1859763))) (node (node (lf 1155211) (lf 1135009369605242938) (lf 1155211) (lf 1155211)) (node (lf 1396180759362191382) (lf 9298185932829023305780) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 794711) (lf 9371981942711529554020) (lf 794711) (lf 794711)) (node (lf 141304358887615) (lf 936849887495585812) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 963870385950048390) (lf 119855693889626) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8338874188302428700867) (lf 918836583800078394) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076843046387410583718) (lf 1022424878290599968) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473717) (lf 855780696558796826) (lf 3473717) (lf 3473717))) (node (node (lf 10773132748219717271556) (lf 918834384642424878) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 44535388872717) (lf 8412679180088710447180) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 1022425980218163268) (lf 15906676941) (lf 15906676941)) (node (lf 3375461) (lf 882806693175001126) (lf 3375461) (lf 3375461)))) (node (node (node (lf 122887) (lf 819754097153851444) (lf 118760007237720) (lf 122887)) (node (lf 62125695688721) (lf 7527109350565335220276) (lf 62125695688721) (lf 62125695688721)) (node (lf 972895731106496662) (lf 9371954913417183887446) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16443547829) (lf 1153012773601722382) (lf 16443547829) (lf 16443547829))) (node (node (lf 3288473615) (lf 1080976069681348684) (lf 3288473615) (lf 3288473615)) (node (lf 101717107974313) (lf 837769594302578742) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321753) (lf 1022399588180606988) (lf 6510321753) (lf 6510321753)) (node (lf 3162371) (lf 1153040261795479572) (lf 3162371) (lf 3162371))) (node (node (lf 14564139161) (lf 1035953267681312868) (lf 14564139161) (lf 14564139161)) (node (lf 98530627489893313900199942) (lf 102262635085882) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404841) (lf 1022425978204897318) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375425) (lf 738678305993293856) (lf 3375425) (lf 3375425))) (node (node (lf 88858040197222780681601030) (lf 1080966172666970158) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062963875027648652) (lf 1008918474770874444) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175194343) (lf 124809066020952) (lf 16175194343) (lf 16175194343)) (node (lf 3285391) (lf 972881984928546864) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1646727) (lf 1144013270459334708) (lf 972886377337913414) (lf 1646727)) (node (lf 12148170915) (lf 9371864822732938641460) (lf 12148170915) (lf 12148170915)) (node (lf 123159866687688) (lf 9298167939321234718810) (lf 123159866687688) (lf 123159866687688)) (node (lf 16577781975) (lf 78071500079118) (lf 16577781975) (lf 16577781975))) (node (node (lf 14027071633) (lf 131950455947342) (lf 14027071633) (lf 14027071633)) (node (lf 11585104749883086422042) (lf 100063611830326) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709555343520) (lf 140747018625038) (lf 123709555343520) (lf 123709555343520)) (node (lf 3293453) (lf 1153009475603660822) (lf 3293453) (lf 3293453))) (node (node (lf 10738679956) (lf 1144040758115811430) (lf 10738679956) (lf 10738679956)) (node (lf 5436416069) (lf 9371927876426256826426) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 140754334122032) (lf 909355) (lf 909355)) (node (lf 3490125) (lf 140749837697056) (lf 3490125) (lf 3490125))) (node (node (lf 7046766629) (lf 123151745400878) (lf 7046766629) (lf 7046766629)) (node (lf 101553901350691461164236816) (lf 9372081008709192351820) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 141303419347153) (lf 882806691430170636) (lf 141303419347153) (lf 141303419347153)) (node (lf 3408249) (lf 12348784700) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1812062219) (lf 102263507501114) (lf 1812062219) (lf 1812062219)) (node (lf 11363716799950764670996) (lf 9371909858729212428340) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 6510321755) (lf 9372081016405773746266) (lf 6510321755) (lf 6510321755)) (node (lf 2056411) (lf 140747018567694) (lf 2056411) (lf 2056411))) (node (node (lf 1220629) (lf 1080981567373705302) (lf 1220629) (lf 1220629)) (node (lf 17047216314) (lf 9371927874227233570870) (lf 17047216314) (lf 17047216314)) (node (lf 107598678076771388835266596) (lf 1022425977131155478) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227943) (lf 140750240268310) (lf 3227943) (lf 3227943))) (node (node (lf 270353) (lf 1144052852273938437) (lf 270353) (lf 270353)) (node (lf 1663051) (lf 9298239979323086733370) (lf 1663051) (lf 1663051)) (node (lf 2056395) (lf 15235268668) (lf 2056395) (lf 2056395)) (node (lf 3277145) (lf 972865486616985632) (lf 3277145) (lf 3277145))) (node (node (lf 3959775243) (lf 1035947767908483118) (lf 3959775243) (lf 3959775243)) (node (lf 680003) (lf 1026943867054456910) (lf 680003) (lf 680003)) (node (lf 974931) (lf 5682272792713718054926) (lf 974931) (lf 974931)) (node (lf 3408255) (lf 118759604584536) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 286739) (lf 98964972404782) (lf 140753059119208) (lf 286739)) (node (lf 12550758563) (lf 1026943867054456878) (lf 12550758563) (lf 12550758563)) (node (lf 14430134419) (lf 1035953265466703950) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 855766402102116366) (lf 2023669) (lf 2023669))) (node (node (lf 10403045515) (lf 981886982274367546) (lf 10403045515) (lf 10403045515)) (node (lf 134702591025301) (lf 981883682867068980) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718605901) (lf 9371972933313251541088) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020088513050675216444) (lf 828750302298767380) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 810731505810817156) (lf 1008926169741606917) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 175925887369248) (lf 9371954895824997842998) (lf 175925887369248) (lf 175925887369248)) (node (lf 8707908163813707907236) (lf 792718203456716826) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3408175) (lf 8560262110191096102934) (lf 3408175) (lf 3408175))) (node (node (lf 1335331) (lf 837768490630152238) (lf 1335331) (lf 1335331)) (node (lf 6107553867) (lf 963882476215320652) (lf 6107553867) (lf 6107553867)) (node (lf 7584194661) (lf 6644531260) (lf 7584194661) (lf 7584194661)) (node (lf 3473755) (lf 828753601907441700) (lf 3473755) (lf 3473755)))) (node (node (node (lf 7158066364012550996100) (lf 126452763508782) (lf 140751984590908) (lf 7158066364012550996100)) (node (lf 61026184060967) (lf 1144046255204073518) (lf 61026184060967) (lf 61026184060967)) (node (lf 12544308438262711091220) (lf 8412697199984778100822) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 8121131109) (lf 7231844330904412749838) (lf 8121131109) (lf 8121131109))) (node (node (lf 1171471) (lf 1144016568994218042) (lf 1171471) (lf 1171471)) (node (lf 135802505339063) (lf 9371981916323250487348) (lf 135802505339063) (lf 135802505339063)) (node (lf 8523571287) (lf 9372081021903331885156) (lf 8523571287) (lf 8523571287)) (node (lf 1153061709118554302) (lf 882786895388966932) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 5972893717) (lf 1026943869269082208) (lf 5972893717) (lf 5972893717)) (node (lf 6778626117) (lf 8486421110491804434490) (lf 6778626117) (lf 6778626117)) (node (lf 66528037642343) (lf 1044959918857977888) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473719) (lf 101165405274138) (lf 3473719) (lf 3473719))) (node (node (lf 12148056227) (lf 1026920777309929518) (lf 12148056227) (lf 12148056227)) (node (lf 100344827939109294114947084) (lf 9371909871923351961676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 140752723673156) (lf 1957999) (lf 1957999)) (node (lf 3539301) (lf 140748628918310) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1237127) (lf 981883683739484212) (lf 7674737355146901635140) (lf 1237127)) (node (lf 16174686353) (lf 8486340042399976734772) (lf 16174686353) (lf 16174686353)) (node (lf 1777753) (lf 9298194958719975735382) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 101164599705614) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288604689) (lf 1144026464464650316) (lf 3288604689) (lf 3288604689)) (node (lf 833265998702641304) (lf 8043699250522946633782) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510223393) (lf 1022435872064864268) (lf 6510223393) (lf 6510223393)) (node (lf 3383707) (lf 7969687076654419230742) (lf 3383707) (lf 3383707))) (node (node (lf 12550627467) (lf 1135032458745249797) (lf 12550627467) (lf 12550627467)) (node (lf 127008023044291) (lf 8486466146488078221370) (lf 127008023044291) (lf 127008023044291)) (node (lf 8855486620552901755048) (lf 140748629237798) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3547567) (lf 828759099197227040) (lf 3547567) (lf 3547567))) (node (node (lf 127005875298467) (lf 963882476215304238) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302181903) (lf 1026932873280389196) (lf 5302181903) (lf 5302181903)) (node (lf 62129856913489) (lf 17181728860) (lf 62129856913489) (lf 62129856913489)) (node (lf 3482023) (lf 1153030368069730352) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1253521) (lf 981884783251111990) (lf 972891874896052304) (lf 1253521)) (node (lf 12550824099) (lf 1035926877187457076) (lf 12550824099) (lf 12550824099)) (node (lf 123159866572952) (lf 9298185953719744233562) (lf 123159866572952) (lf 123159866572952)) (node (lf 1693419988264583272) (lf 104463134851086) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3422773267) (lf 138547391594574) (lf 3422773267) (lf 3422773267)) (node (lf 1126002723126591642) (lf 8412679167994082541622) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 843875) (lf 1022408384810631188) (lf 843875) (lf 843875)) (node (lf 3293461) (lf 101165136576534) (lf 3293461) (lf 3293461))) (node (node (lf 2214813711) (lf 1135039055815114757) (lf 2214813711) (lf 2214813711)) (node (lf 7047159881) (lf 9298167921729048674362) (lf 7047159881) (lf 7047159881)) (node (lf 109412288176133264657432618) (lf 15235268792) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3244369) (lf 140748226265120) (lf 3244369) (lf 3244369))) (node (node (lf 15637749927) (lf 138546787237934) (lf 15637749927) (lf 15637749927)) (node (lf 132506252353737) (lf 1080981565829988430) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419117745) (lf 140746884087820) (lf 141303419117745) (lf 141303419117745)) (node (lf 3187075) (lf 12752191580) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 112159112134702) (lf 12751437884) (lf 1335429)) (node (lf 11879620749) (lf 1144037459110920238) (lf 11879620749) (lf 11879620749)) (node (lf 6241853523) (lf 1144039658134208590) (lf 6241853523) (lf 6241853523)) (node (lf 2007219) (lf 8559964868217642598414) (lf 2007219) (lf 2007219))) (node (node (lf 13624369291) (lf 1008908580172857402) (lf 13624369291) (lf 13624369291)) (node (lf 1098979476296319124) (lf 8486511179185817124916) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8389369933) (lf 9298240000213807661152) (lf 8389369933) (lf 8389369933)) (node (lf 1153060609606975724) (lf 7305649324896429572116) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5838921751) (lf 1026940570734198874) (lf 5838921751) (lf 5838921751)) (node (lf 97322144410151951708749891) (lf 9298185933928534933558) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 108203214782563847118798918) (lf 1022435873004388378) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211569) (lf 828750302701420570) (lf 3211569) (lf 3211569))) (node (node (lf 2886000675) (lf 1026919677798285358) (lf 2886000675) (lf 2886000675)) (node (lf 13758980235) (lf 1035940071326990412) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 17181728828) (lf 7315693645) (lf 7315693645)) (node (lf 3244383) (lf 1044936279626416164) (lf 3244383) (lf 3244383)))) (node (node (node (lf 303109) (lf 8926461998) (lf 972885284402954308) (lf 303109)) (node (lf 11142328842871013457934) (lf 819754093462863924) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 48934106488855) (lf 9298140915524447191126) (lf 48934106488855) (lf 48934106488855)) (node (lf 1024117) (lf 720654011879129102) (lf 1024117) (lf 1024117))) (node (node (lf 79174434898054) (lf 981896878013235276) (lf 79174434898054) (lf 79174434898054)) (node (lf 135802505322647) (lf 1144013269855305780) (lf 135802505322647) (lf 135802505322647)) (node (lf 1040475) (lf 1144040757646000230) (lf 1040475) (lf 1040475)) (node (lf 141304358904033) (lf 882809990501924884) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12416393367) (lf 1080987064931844192) (lf 12416393367) (lf 12416393367)) (node (lf 918844288368394372) (lf 9371864826031473524794) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454227497) (lf 1022424878559035428) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440955) (lf 104463940157466) (lf 3440955) (lf 3440955))) (node (node (lf 15369314469) (lf 918836583665713198) (lf 15369314469) (lf 15369314469)) (node (lf 130306155323589) (lf 8855419052257054507084) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584210991) (lf 124807858061382) (lf 7584210991) (lf 7584210991)) (node (lf 3457383) (lf 1153049059096592422) (lf 3457383) (lf 3457383)))) (node (node (node (lf 335889) (lf 1035926879268028468) (lf 1153035866970128452) (lf 335889)) (node (lf 3959857203) (lf 918833285265195060) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 1135024762164019286) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800631) (lf 936849887092932622) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715087) (lf 119855827861582) (lf 10805715087) (lf 10805715087)) (node (lf 33539064487963) (lf 918834387595395126) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332287299617) (lf 1022405085873045518) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260681) (lf 828750302432985110) (lf 3260681) (lf 3260681))) (node (node (lf 981886983751221386) (lf 1144039658604183652) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1035945575462789254) (lf 9371909862027747311674) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 909421) (lf 1022424879364341808) (lf 909421) (lf 909421)) (node (lf 3162439) (lf 101165807665184) (lf 3162439) (lf 3162439))) (node (node (lf 1035927981128999046) (lf 1035940071326973998) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 62127843434573) (lf 1035940072535146572) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992432) (lf 1152999579327774732) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3391859) (lf 1044931877553274928) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1646745) (lf 100064484589622) (lf 1044953867785830488) (lf 1646745)) (node (lf 33538661834773) (lf 1144013269854961716) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584816600607743361050) (lf 9298194960918998990938) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1693419988130267224) (lf 891790797719519246) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14161191059) (lf 981902375571374166) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860085) (lf 9298122883533751631926) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859779) (lf 1022431474555158548) (lf 1859779) (lf 1859779)) (node (lf 3178789) (lf 104463671459862) (lf 3178789) (lf 3178789))) (node (node (lf 270351) (lf 1144046255673950320) (lf 270351) (lf 270351)) (node (lf 15638012103) (lf 1026922977675739194) (lf 15638012103) (lf 15638012103)) (node (lf 1941675) (lf 12348842076) (lf 1941675) (lf 1941675)) (node (lf 3391829) (lf 1044939577892864032) (lf 3391829) (lf 3391829))) (node (node (lf 12416589993) (lf 1035945568885194798) (lf 12416589993) (lf 12416589993)) (node (lf 1080978823225868432) (lf 1008926169741606990) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9445818464107209818288) (lf 140746884349964) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3416479) (lf 1044942878038360132) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335431) (lf 117656670355502) (lf 972885277557686332) (lf 1335431)) (node (lf 129754184630436) (lf 1135032458745249838) (lf 129754184630436) (lf 129754184630436)) (node (lf 6241853509) (lf 1144040757645852750) (lf 6241853509) (lf 6241853509)) (node (lf 2056419) (lf 855768601125404686) (lf 2056419) (lf 2056419))) (node (node (lf 9887797105876965343236) (lf 1080966174210916410) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1499191) (lf 9371954894725486215220) (lf 1499191) (lf 1499191)) (node (lf 794715) (lf 9372081019704308629600) (lf 794715) (lf 794715)) (node (lf 2089087) (lf 101165002358804) (lf 2089087) (lf 2089087))) (node (node (lf 819738705199775878) (lf 1080983766262743130) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 13624729795) (lf 9372026953419035902006) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394310) (lf 1022413883174158368) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375413) (lf 1153009475872096282) (lf 3375413) (lf 3375413))) (node (node (lf 8338730055520019054755) (lf 1135006070465789998) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 1144026463994495052) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 16845881436) (lf 16175177933) (lf 16175177933)) (node (lf 3473761) (lf 7305793448880598712356) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1351813) (lf 138547525812270) (lf 140750777466950) (lf 1351813)) (node (lf 3288719401) (lf 8855256909476329340980) (lf 3288719401) (lf 3288719401)) (node (lf 119311441649815) (lf 8855446079352376918102) (lf 119311441649815) (lf 119311441649815)) (node (lf 958517) (lf 1153011674090078222) (lf 958517) (lf 958517))) (node (node (lf 1187857) (lf 1035940071326973957) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 8264979114614571089974) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1040463) (lf 9372081028500401651824) (lf 1040463) (lf 1040463)) (node (lf 1157564759124345056) (lf 140750240251924) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 14563877013) (lf 1135030260460388448) (lf 14563877013) (lf 14563877013)) (node (lf 1026932878649892996) (lf 1026922976333381690) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66528037642281) (lf 140752723410980) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244349) (lf 1153049058291286042) (lf 3244349) (lf 3244349))) (node (node (lf 1368103) (lf 1008908577555300398) (lf 1368103) (lf 1368103)) (node (lf 8707800064226900869260) (lf 8412724216084984234060) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735119) (lf 124808529150032) (lf 8523735119) (lf 8523735119)) (node (lf 3441003) (lf 101166881669168) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1187975) (lf 1135006071070359604) (lf 936857580318883910) (lf 1187975)) (node (lf 92484965266054652776169490) (lf 8855355988668131672116) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 103972048137830297584074776) (lf 8486511200076538052698) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114783975) (lf 140749837549582) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456909) (lf 131948912164869) (lf 11879456909) (lf 11879456909)) (node (lf 11585104750433446281242) (lf 981884780365332534) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 141302345441441) (lf 1022431474152505358) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195149) (lf 7969714098252183502870) (lf 3195149) (lf 3195149))) (node (node (lf 10805747853) (lf 126452897874022) (lf 10805747853) (lf 10805747853)) (node (lf 5436416071) (lf 8855419042361449857082) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 96765278388272) (lf 892971) (lf 892971)) (node (lf 3375437) (lf 972878685319921696) (lf 3375437) (lf 3375437))) (node (node (lf 3288670247) (lf 1144026463994478638) (lf 3288670247) (lf 3288670247)) (node (lf 62127843418129) (lf 9372026965513663807564) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419363537) (lf 1153009474932572172) (lf 141303419363537) (lf 141303419363537)) (node (lf 3539315) (lf 107764488110140) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1006739467) (lf 1144014369970962486) (lf 1006739467) (lf 1006739467)) (node (lf 11363716799950764785684) (lf 8855401024664405458996) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 137453651968154) (lf 9372026973210245202010) (lf 137453651968154) (lf 137453651968154)) (node (lf 1007675) (lf 8560226076996030562318) (lf 1007675) (lf 1007675))) (node (node (lf 12013756563) (lf 1026938371845161046) (lf 12013756563) (lf 12013756563)) (node (lf 12819316918) (lf 8855419040162426601526) (lf 12819316918) (lf 12819316918)) (node (lf 57731139018789) (lf 140752723279892) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309861) (lf 936853186164686870) (lf 3309861) (lf 3309861))) (node (node (lf 188431) (lf 139646903238776) (lf 188431) (lf 188431)) (node (lf 14564335817) (lf 9298194943326812946490) (lf 14564335817) (lf 14564335817)) (node (lf 1958059) (lf 17181728952) (lf 1958059) (lf 1958059)) (node (lf 3359063) (lf 7969930276531855818784) (lf 3359063) (lf 3359063))) (node (node (lf 3959808043) (lf 1144031961552699438) (lf 3959808043) (lf 3959808043)) (node (lf 1728595) (lf 119854821228622) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 828743704826249230) (lf 958547) (lf 958547)) (node (lf 3539325) (lf 972891881070067792) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597579) (lf 119855827861550) (lf 972891874627551292) (lf 1597579)) (node (lf 129754184581260) (lf 1135033558256893998) (lf 129754184581260) (lf 129754184581260)) (node (lf 6241689621) (lf 138546787582030) (lf 6241689621) (lf 6241689621)) (node (lf 1728691) (lf 6493974567954688507918) (lf 1728691) (lf 1728691))) (node (node (lf 13758472331) (lf 1135009369739460666) (lf 13758472331) (lf 13758472331)) (node (lf 11437512780695877238806) (lf 9371972909123995729972) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8523620431) (lf 9298240002412830916708) (lf 8523620431) (lf 8523620431)) (node (lf 140204310388927) (lf 972878684514615316) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1677910037) (lf 119855828107354) (lf 1677910037) (lf 1677910037)) (node (lf 1613893) (lf 7896125300132025040954) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 1022425977802244128) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522869) (lf 1153018271965249562) (lf 3522869) (lf 3522869))) (node (node (lf 10773348921001831055364) (lf 100060793061422) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51132727140365) (lf 8486466156383682871372) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941733) (lf 1022431477776384068) (lf 1941733) (lf 1941733)) (node (lf 3391845) (lf 972878685722574886) (lf 3391845) (lf 3391845)))) (node (node (node (lf 188423) (lf 837768495663366196) (lf 140751985426520) (lf 188423)) (node (lf 7583703081) (lf 837768491972378676) (lf 7583703081) (lf 7583703081)) (node (lf 1108004270019068054) (lf 8486529212276024311894) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 138554908639412) (lf 828759097989267470) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 5435957263) (lf 1080976069815566412) (lf 5435957263) (lf 5435957263)) (node (lf 101717107974297) (lf 9297996782744185028662) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321745) (lf 1022401787203895308) (lf 6510321745) (lf 6510321745)) (node (lf 3293443) (lf 140747421220884) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 1080989263820882020) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 1135009369000886330) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789388489) (lf 1022431475763118118) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408193) (lf 8560027928508030550048) (lf 3408193) (lf 3408193))) (node (node (lf 88859811084653856798556166) (lf 102262634922030) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465223) (lf 9298167931624653324364) (lf 5436465223) (lf 5436465223)) (node (lf 17114734831) (lf 1044959922616074328) (lf 17114734831) (lf 17114734831)) (node (lf 3375473) (lf 104465416552496) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1187973) (lf 837769595174993974) (lf 8560262136579375169606) (lf 1187973)) (node (lf 12148170899) (lf 963869282075787316) (lf 12148170899) (lf 12148170899)) (node (lf 1008925627905540248) (lf 9371954915616207143002) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577781943) (lf 140747018305550) (lf 16577781943) (lf 16577781943))) (node (node (lf 14027202705) (lf 8053702661) (lf 14027202705) (lf 14027202705)) (node (lf 105015911276699) (lf 1135007169977630774) (lf 105015911276699) (lf 105015911276699)) (node (lf 140752589619360) (lf 140752723230734) (lf 140752589619360) (lf 140752589619360)) (node (lf 3326221) (lf 1153012774138593302) (lf 3326221) (lf 3326221))) (node (node (lf 10738679948) (lf 1144040757645852679) (lf 10738679948) (lf 10738679948)) (node (lf 5973286981) (lf 8412724206189379584058) (lf 5973286981) (lf 5973286981)) (node (lf 811083) (lf 12348842044) (lf 811083) (lf 811083)) (node (lf 3359055) (lf 104464342548512) (lf 3359055) (lf 3359055))) (node (node (lf 7046832169) (lf 125351037091886) (lf 7046832169) (lf 7046832169)) (node (lf 123709085556937) (lf 981902372551442510) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057660081) (lf 972878683977744396) (lf 132507057660081) (lf 132507057660081)) (node (lf 3424633) (lf 127555697705020) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2885804043) (lf 102259816349703) (lf 2885804043) (lf 2885804043)) (node (lf 101716973740197) (lf 8265123228703135580212) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332555817037) (lf 8486529217773582450784) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056379) (lf 1153049057485979662) (lf 2056379) (lf 2056379))) (node (node (lf 3556974613) (lf 117656804851798) (lf 3556974613) (lf 3556974613)) (node (lf 17047216310) (lf 8412724203990356328502) (lf 17047216310) (lf 17047216310)) (node (lf 134705812644005) (lf 1022435872735952918) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309863) (lf 891795195766030358) (lf 3309863) (lf 3309863))) (node (node (lf 794657) (lf 1144052852743716988) (lf 794657) (lf 794657)) (node (lf 5302231115) (lf 9372026955618059157562) (lf 5302231115) (lf 5302231115)) (node (lf 2056363) (lf 12751691836) (lf 2056363) (lf 2056363)) (node (lf 3342681) (lf 1153040262600785952) (lf 3342681) (lf 3342681))) (node (node (lf 10994520702000933650442) (lf 1080983764853276718) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 679955) (lf 1080987063388209230) (lf 679955) (lf 679955)) (node (lf 974899) (lf 5903633721598635327502) (lf 974899) (lf 974899)) (node (lf 3441023) (lf 1044953873154637912) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p36593 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dcc27b8f3ca3b7080c0a9821aa3b30db41b9831ca3af016c00b81b4a3ab011c02482baa3a73c5476c81711c5d474683e879ca39f139c2da8653239d47360fb91cca39f06ec28851cd8b721cae338872aa397123c43c427b8c5a163427286710f3a1c5c3f584fd04f6107c34451c98c5a1634342c6710d09471e10182189f0f00cc01c83e307791ec612684e50b6a194c0dd8f870532148439485110e8e1ec28e2c1f721d11a1e3388686a12707dc84951c3836e08d411650dd85ea46b2395c68521ba1caa3b0c7c70ec147063fb87450605447e338911f0d0946fe1278274a37b1fe48dc51bb806600dc8d851b9849a0a628dbc5770bdd46d638587308fa31f841fb87d0a1eb16d432981bb21ea08c2382c7fb0e0935160ea8d44a333466402951b380a6466404d51b1840608728d7c17f126946b62df86a29f4700cc01b85eb0aee08627cec0ab1cc13e1e01b80391f0e3e8c27b8f9ca35716f428c51a9a00e3e4427b8ff0a34f00dc01c8f391eb613dc7a951a5a1461cf28d1c26105651e8e3e387a2a34319ec33f82fc8d9b1f643668052a2df0f6c8b78052a2e3014c8b8819ca33f1e843f087f08dd31f9c374517b827245ea3e7c7ef0f9e1812371c7e90dc546762438bc0a337014c04a91998dae1b2a8cbc431078e232a8cac48f1751464e8c98491092612545f65193a32630142528c3ca327129c2558be0a3232fbc2588c24a31f30c424c8bfaa31b126c24f8bdea317462c23e8483177d462e62e8489176546261f48072a30f0a6c3ff87258fc21c928c2c7e10fa31f4430247198fde1c62370c7e70dc1459e8c29167185d461625384b117f1460e2418bdca3031d9436bc7e90dad45fe17e82b2a2fb04ec8bdc0db00e545e606e8072a2ef028410d5175863e10825f1c4a709562f8a8b9c053033e45c637886caa2df1b343ec8766a2db091c03946f38fb21bca8b5c94f12a201ca83fd07f060545a609e8072a2cf12ac5f5516583b606728a6c67d08ee11d42ba914ca2c7452423c8583081610248b0c20522bf0804013515d81ba061403783f2a2b709a413391128e6b1cd43a3878aa2b319ec32b85c10d45455e06d81848ef31f843bc515581be01ca8a9c7470e69454619390528ff31c9c3d7c7c70f5d1cae3fc872b0d3319cc34c85ff05a9453e85187eaa29b184c35450e98cee43a2857c6770282420416b8565215d452e33f86928ebf1fec3af51498af2186c23c51478676143a8a2c0d10161450e29185cea28307bc165513f86ea01ca89ec67f22760b9c83d826704d2445a367c6cf00a544ee33f8581040e082483c513983da152a28ac5150a911ee63dc8566a26f16fc35051358ce218bc34251158cb21a8223dc67f0c3e099c134911508f51fb633f814b08ee11d42c0861f05d11b0636087eca2670f3c2e851318b320f8c1dc512d8b4a44b2897c203225b029410d47818ff61e02895c5bf0d4d1e663f687ef0e7d1b0e361879888c303c408e445d88ba01bc2305129a1ba1c12893ca79096629aa221c67f0296434a21ec4430c2610f2892c5b9224719cc3278698a24319cc341911f8e1a4476339864b0b621a62345c5910c5e1a2a88dc6ab0d451ece27684f103951b1e36387b30acd44662b387eb0ff61eca3c4c6c30f111e0e3f78782a22f0e4c88ac391004d444e1c7838b004d4446310910f811e0c6c07c8026a21b168c10b50eb8b4a43aa885c5230a21442627784f1004d1d6e3e3875aa20f168434951058b9e440e3f687ef0f81440683e87bea1ff1c143fd87bea1fb169486150fb8ce61a6287cc4eb0b3e430a87bc0a504311c3686e87f88d8b1b1438650f58a221c243d6c7e10f5943ce0fb822c858b0b142b350f1895a29aa877c0d7049143b62b387870f8e1ee2875c0a5043943a612882d4a1cf07dc12882dca1cb04c408b45738aea15cc23950e3827a0b2a870c4b714d5437e3c090dd8ff61faa385c7c70e15436e05a80b30036019c08c50d981d2041a0e4c04903911b3e3de86cea1af0c441a54295806e07840c881b485170a2c3078294a1ab01240f181c8a1a7100c23a40ef81de03b431050d184b60b82867c1170cc20462866c36b07dd432e30a861f0875432601a813500e5431e0f181e1042d43161b4836b0765430e33f82030b05430602481e500e542fe1c685829f0b3e142e58f7aa17b054414950bb82ae0a4a85cc15302ae3a123dac5670a221ed43f787aa8de31fa437850b78272061285ac04903c6073a3a7c7e70e9d42ce26f84db0302060c858c3df00e542be301846e8d1f19e42cd86390d1d42b61bc8072a157429c34490a98fd61b1c39587cd05aa158430250a78aa2155c30282d50fa21f8439750a580ce117a851c7fb0e550fc633982510c9e0b7484a869887d70fac03583f0a1431e041fd83270d8e1db4210450389d6140a84fc6610c41427633e838d08f1426e33c85a1071a1a5430684788e8b1b143a2509982820b7284bc32d004d423616b85f9211942563fe872d8fde1cb2849c24f05a942460bf8304a11f0c9c80c508d85b2155c342508b86ea152a172c20305c9422613082fea10f159c3fe82c58fde1ed2161c2c500da0b0a842c6250b221a12841c62b0cd1420633a814105b141fe39e907d8ff61fe283dc4790c3e0b9a83cc4790812102c0135077862e0d422a2c65b0d51150e2a180710a89) (ReplayFast.packedGroup 6 0x4a1e12d82e2a50b16ec36352838a421462940c0ab0b7608ba93fc6d30fd549f611a912ea4f701c40368466a2cb18948b25279849a292293bc581043549d612882d6a28f04c408d50dd8e3e1812853c1e5039d28de86e8a37228e1ab485351118d3a1a6c88890c2a4e704ec233923b80d60612911c1390591483e0d990eaa0f3019c1fa4acd84b60a3a51bcb1520f2488c3068475027e11cc2c0837d0ada4924566848f0c5e164434187f30eb61e8c907814b157648bc1278a370c7a47dc5855079962a488c853923b091e2b34924840320f148ee907862f0d0e1fac85190790cfa100c869865908e604fc2ba85790d52188412582df247549c60968116a4df06cc2cf8508a4db019c233526b8aaa1a0a934c63b24c1499e0a5913ca4cb0e3491f526382964272930c5a30d29497e1fc8420a4bb080c170525b84b6188292cc5a5014a0ef292bc78d0cd1495604983a8a4a71ff43608682a4a316343168682a49f022405a524d84064342925c1a7042d49261c68472a48f0c5419752458cae490e2e086a0a483148428b523f8b4a02941dc523d8e8e1d9a91dc2d7157548e60558e6aa46f1c3434252358eea1fd2919c24f05de48ba918c311069148be342914f05ad48b60b58e7ca4571d6c3b9522982ca3bf2913c1e70391489607890cea4472b6c2568af6a28f451c58047cd8f9a4886332921f8eee1f6a90ec5210cc9486e3c48714a3ff166c8ff50dda1ba429e8538b16a1bb437483c52198d821f7286ed0dd2229485e078812f022d485609e8466a42707cc2a352118c4e1494333520f85e20bb451b8abb241b052c905c25b2413080c1735207810e02d2902c525021b163c086520383660a32900d0df0d111ba608886e90d7d47fe31c8502a3fb021c8a251fb810e02c28fcc17f1f0546ce27c917b88421dd43d25165891a458e2c88682a28f128456d511b81a602ca87ac5a10d1943762ba8adb095a41ec57b50db83e2151a855c023022d429e25b8adaa13303c408b50938c521144332508d887a10ec2038116a0f7100c239507995d612cc56d47fb83e2152a3f7c0d10165043619384f88217042c08686bd0d7d1fa622586648fcf00ac8d947e18cfa458a3efc1eb058d1f6633890aa815f011405747d78cfa41e22a9c553214d1f56338908c8fa7139c87a47cd8ca2451a3e3c67f20f51f1633b90988f7b19ec86e47bb8cee424a3dcc1ef22f51ede01791648f53011c86d479f8cf6446a16cc67705b113e627284f8820300b4080450f89ce143a0cfc02f033d0676017819c865300c419440998056026204ac02b0129025e0158096813700ac04d4111807e0442056c03d015906fe02081be838301040e041bd808206f219fc043067d0d060218340867b010c19e434380860d0a288c4e70a211dbe3f7876e8f371fbc3cf46d38ff61b4a187c7fb061d1dde3fd87a88ed31fec3bb47218ff61c8237ac7bd0de91b6e3de86da8ea31ef43b4474d8fb21d3237ec7d90df91d1e3ec87508e531d1c394471f8e8e1c7a3bac79b0ee91d763cd875c8f431f1c3dc47938f8e1f123c6c7e10fbd1c6e3f0871a8ee31f843b8477f8fc21e8239dc73b0efd1dae39d876a8eab1cec3aa47138f261c4a37fc7930dfd1bde3c986f68e971fa43a542578fce095a0ffc7e703fd1af63f386bc8e931f9c3c646fb8fce1bea302c7d70c091c563ea86048e071f4c30246d38f9a18122b3c7bb0acd1b463db8566861f1d2418742578e2a095a0ffc70303fd014e36980528d971b4402946c98d96014a35fc6c900a5002635f8008a3ef0c9c2c786330752024c10e91f5833213f2885c5a909ce442a16ac67705a90b7633b82dc85af19dc16b42db8cee0b6a341c6710d051a263388688a10b19c4842446f8cea11ba27dc4e509f513f627284fca3cb012c8f251e3808a478a8ecc4ef23b1439602390e4a35b19ec8d65145808a45128d5c4ed235544be2d2912e9f0f165c7c342e58cfe0b92895c67b225544de33d9136a22b19ec88a50cf808e433a8f9c1e10391436601a90d8a1af012c86b510d84064432230c04708c1441e33c9106a1a719f486950d18cfe43420e5c0490395073602481cc83a301240e8434d80960d321a8c04b06a10d2e025834a8693012c1a4434f80960d3a83bc04b20ed1a9633d86a48d4719ec35146a78cf61a9a350c67b0d411aa633d86a88a8b19ec2a241cf8092073a23bc67d08ed11d633e847485d319fc17444738cfa11ca23cc67d08f11a4633c8690832f13c40cb431d89de0c7205ac0450169147e276851e8233011c08c411d808e047208dc047023502ce02280b2816301140584107806a041a08bc047022d141627585048a3b13b428e451b89da146a28cc4ed0a31145e2768516836b00dc0da433180720cc2197c039065d0cd601c8334866700e4199433780720cda170c67f05c10b8e33f82e285cf19fc173450789d6141a284c4eb0a111a5633c86948d2719e4349468d8cf21a328f3c04523cd478633891e0a3af00dc8eb51498cfa45223d9c0490f6547c60bf8f4c8d7b1af400440af815e02240458582a3df014c08086e30d9547b6514823b196547ae1a684ef06321882104c57b0412081c31091e9880a101c013431b86360e5400d840ca3cf034c8f151e5862e0d2a8f1c08b0161478633a867716b5477e25b84b517d54776025843c9e7b)) (q (ReplayFast.packedGroup 6 0x78c0e553d581d6020c88453d38d5644da9e8c0df07e54f3e31c8694a79b05240a28026a79716ac32190faa51f18f4947451586de14529e4c36309860efc19e923d07b14f1e2cf85028a2b079c28a53c586220cca9e1c131086e4f061b68462a1b304ac86c53bf83c607c428e52278a3e489c28b53bd8a1207b428153bb87aa0f444e253b98b3a0cb428453b78b4a08729b2c62726c94ed606b80df076d4ece06791fa8bbf177c2ed8582a7630e3423b447b8c3e11ea9d7c2f50a894dee193937a8be7165495845f18be615a42f853ad8b2e0f8c2f453ab825a04629d4d0df08dd4e9e34192190cc9067e0ee819e9e4305a479047cd8b5a139c29387cca74b04bc08d53a38eee1faa23dc479072611ea9d0c40308754e7e2cf821aa73b14ac33252bf8cfe4afa9cdc7ff0f1a19929ccc6ab0d194e5e9b18664a72b199490f850ea727097c0778292a72343ec2ae82d4a71f1c6c3c6918504ee4e362088668a717199c9c4c78d0f854e1e13082e085a7158416987cea70b16fc88a53838f421c0a9c0d2eb21f54dfe12787cf0fba199a86ed31d049a43729bec7a30f0d4dee27c83a326f31d743d2537786ea0cda9bac24d0da54dce21f872502120a6a9b8c31f074546968d28302a6df19ec32d936d84b21882880c5ab0c8614ac88090fa8147028c1245355a6aa20029b5c1b30b3e085a9b4c5cf09f61e6e3cd87c0a61f4c3c3ff53678a5613ec9b18666a6cb14ac27c53638f361f729b0c7a325754d7e09d935d81ba06129adc25f02060a3a9acc21f0436069c1028026a6af148c27c53558f26173a907c203241d4d4e31882ef0d094d46407881124ce27228fac31f23e94d3e201909ca51f167c9475101a20217329a6c48b0c5e1a0a9a5c2ab21c94d2607a80f30c410ef62b48575076d0ed61de856d07690b0612e82630581099e133820705cd4d162cf8504a1ef00ac06286be9baf15bc2c083b88e2718f428446ed8eaa1bb237dc5c10d5106fe36587130485067e020802f0312375c0df86fb0dde1afc296819e815b128487b823b015a4d129a3c07125dd47c606f83f4a1ef43dc05685c523e24d1c0bf8e3302ea05dc78b8edd01e20464968c06d25a14d1e06885c5049207bc87b8f5d01a21714124806d00e202b425d84c7098a4ce422f9068a3e343dc8f85345893a276299dc13b030943de99d90f726894cee05684bb08b948ee09d923b26754d169a284c3097e41c29a2d069097a41b29a1c5690aea0ee299dc13b08c943de25d85c522b902b62e284bb015a457499d823b046a44542bb856921ee128410d80a5138a41b4349848d13cd43de99d823b222a15d41e883d5247e2712370d0a301b31cf418240ada67644542bb8569015a036437084c7098241b26ebc02f0a52148c8b946e1847608d47bd8f8507a20f540f690f713890366056933b248a17140bf8f7b1f0a130c7bf837b0a9502b699d82410476196435285c509760fac1cb933f02fe4d0c1f980d301b238cc6eb8077012e1b5437084a101594d0e1b58377087a4bec7ae533f80e201a41f9533b8b8a12ec99f933926763f341bb83f301ba47c299fc5c5267e05fc9a18f7b097e3e0a9a1c4bb2683036c124806d03094cfe7e484bf1fa144162c49104a67b0d6c366533b897613148ae8f4ca673037c1f9929f80e209223ccd29f0f324cde2c4863105e21a1299ac56d0b02085a15cc63b0d290ac615c861505614cce0f992b8a66303dc310532f81a602c2996c4ff03694cae280854c8007040400180948dcf1b9c0ce46dd8dee1b72994c50106651b9e37b86e6815b01dc05640cd810203340584699a0fa428c34c53278c3a184415b53258cee4c8c3d0873110021a62991c5fb0c024c8687d9095a12a0b5298fc1e9036944168828682a63b093413a531b8c5e122c343531981b642da89fc039227d4c5e1b184cf019245ba98ac501066d4c4e245848518ad4c46201843ea61f1e34333530d8a9e43ea985c6490c8e2bba984c669260f1b4c3ed530584a21f62981c2a7054646aa746c02d006200bc7465301826a0a4a6a0cdad1a8214346df51a181a2468405752ff854a046a97ec06900ce0b2a97dc2a5025e0b2297cc6290c6e2aba97bd1e9087d4bd630a861f087d4bce0fb822ea5e3020405852ef80de0b22976c64b223a4844975c78d0ffd4ba60c4819ca5cf00e401983b6a5cb080c9708690a5c719fc130909ea5c3183c17352df87f21b4a96ec12d02354b6e06780b2a5b31c6c13b52d78c4a1a1a174c26105ea0ba496152d584c20bd417152d38b1e4a9216bc24f05d60b5a968c06704914b3e18c840ca59b0e0c1d452cb827e0b9a964c24b05cd08c60db8230a30303141ee9181012d4b1e0788118a58b2cec1e68b28a587196c17a86a285d315dc17447d585da1f52960c1f7210109f60cc827ca57f098431052bd8bfe4aaa95dc19909f54ae61bd854ca56f09348c252b585de1eea959c62f0d0d4ac631d868ca55f19148c252ad84c6072a955c1f70f894aa631e8620a54f050416d52a5864e13f2951c1b305254a8617f9286a53f0bc4182529d84061694861861d05cd4a6e0f48248a53302ac1bf82330d8a159a901c63d24054a5e10482e6a52b0204013527984a249e2949c44b08414a460958116a51f06cc282528d8cba1462945c6530376473c3fcc7f905314a2627386532309) (q (ReplayFast.packedGroup 6 0x1574a66538784064e1a8a1c23b228553d631a94f38a56534aa78c403249153be17e82ff0406052c13082e6a63f16949db931f043553b69688249020e060c0b1538ba716173a91bd23721f546261f39188a9d74d4c8a792b4a9c7148c8e754d38c92199a94cc5bb2531042e01f810aa52f19fc94b54998afa538a929c58924a5001606280048dbb075436e4281826a0a0298bc129262d082633f8208a3d7012c8f5532385d6534a92fc62f24bd158e2c4949885a7158c16945598ab24c8aa72c5c129c953462d59122a84f1654a68433d86b20cf28bcc04722f14aa627592a8a82f0754a0b53e5826a509a908c59927c913a63229210861f13a418754e986e6118a9e7c59d279d51c60f69470a96307b4a58532d83da4cb2a28c13b28a151160f59444a8b304aca2c517183da45c2974c1d525d14d962c393649a5b15ac696534b81e64d2a97fc12f25fd1e7e2df879ea1cf19dc87347bd8cb61ef29e2c36927891bee32b86faa4df18f493754e786d647928f9c19123e5435e1b490d6a7274dbc32d83152726009aa72c657244d538e07c808f029d5386175823b29a5537e178823b23824cdaa6ec2f5270d494e9299122a953097ca54515ba226456c0a182e6a9b71ccc3c4846ea37f18ac8df54d9827e4822a6bd27d060553563859280a2bf0294275838d0fc20eec2c1814502920cb48af54d3a34a50e2a68c6ab0d25533e8a987f70d0d533685182d4a77318f40d990eb27720814100802704be040c14954cb8e6a0b6aa64c54f0aae4c82a63c65f0a3d53161bd8466a2d307bc8b454c386f21794a60c1f10a9952fe3e78723053152f615190d4a9770ddc23154b98b421a529fac2eb27e951c61ba9470867b10ac1df833c824700fc09186cca96f012401381c7022d52d606991faa62b0dd498a54b383de4b4416454b18a0206d2a57c5990bd952b62b48577042d42b60f890aca957023c0468582a953097401353f5849e50e49fa8276829b053401354a78b220e0c24383a2a2f304b48bc525b8cfe496aa52c2f12392486490854a3a412430ca50c14702864422a4fc1c70a31034606880aea4bf123c92f549d86fe0e8aa4dc451091619a42fe8420a93308ec2e7549789de13b430d8611087652561b5834aa927524c5f684ad1861524e25984a917f552462d7822e93c317044f0548f82e610caa46c59b279d522e92e94898b46183c34a54878ffa1cb493a54858352065a9abc58726ad1f36328844b0f99520e0fb83f0a90315a4354547f8b7a145a002d449077e0012998c12f054a045a3bec6cf0efa115a373c6e7020103e607c9330a8c301b40348184841b08342c141bd877e51820c4c189037951f6018835d0d9d51ee1b68072a8f317141f55477852e0bdaa3ac397065d51ce03c80c52332510210fc37b28e5085610a856f043d1bb608886ed068151ce09d943ca8e314042a4546f827a0b22a36c13d28a551ae1ba8332a8d3033c0585467a78e06d21a4c36f06914aa612c92a8a8cb008c185811908520cf2a31c31106d20cbaa20c0c5288100163b387650e8e1b5c002946186ae0cf2a2fc1f300e551769a48118a8b70aac1578620a8b303a408c5457854e0a8431054558cb61a92a29c1f3059551461bb84d508c900160028096a67b010c99e544f801a0054039544d8016004c039544b850a09fc310544986ae0efc1ec40038dae000aa23c06700d6119aa22c27f0369510e0f985488503041c14082870c414ca61ba9328a8830e7404b53eb8b324faaa1fc131258d50f601980d500e550ee1bb84d307e950e617587baa6571894342507f8c9e41fc87d5195862a0cd28c5d32b2315460e8c18c7ca317462c2459194a65712148c546dd81321b74974517186ea4caa37fc189008245c20e0c6ff038150de03680710666008c0835435804a0084199806f020d50ce0358069066650c601281b4a85f03c487250a580d64292a16c1f303d61412a15c3f307da50a62cb83baa4630da49185427850e0b2a856c0df2159509631d86390369339e673850d19d9508e2178d029a9b35841808d4ca81b021c8844d2d8af65032674cd2d1ac209cc6744cd78176335aa06c21d281a086aa10c5a30c161a52a0fc05d00b2119aa0ec6ab05f9506e09e837708cd50663c98786a81713b4a05832717a62f3e2918bcea81714ac29283271799351607d91089a6b502c6d2835d1b7134ae6958d451a69505e13992e8a82b178c2a15413806e00cc10e54118182503e03c8094a81b13ac278931ea6030b0c98082c89a5707740ec8d2aa8170d941b08d9ea81306248b852eba5d64472a03c0c101923312371c6cd0d921b64001c6e3000550160688248a8070a0c9fc5401a712173a9ffc13d06da119a9fec06f00e20b2a880c58722014f2621593c895432a6c2928aa0a7f713ac27681f30a9201bc16553f989d613c49ed53f7a7ee31fc2958c88a7ef14942938c80a7eb428c38b53f389ee34729f8c12f27df184430d84ed09de0d2c22053e3a7de34949f18d22a7df4fbc26784cd1b794fbe6db84cb1b6946ce2c7832723654fb66d3841b1b814fae12385eea7d313ac2778332a37b194c8e781bb23794f9e6e08dbb099e34a29f2c24503e617aa9f1c4c91a414f5601a93d4a7c30dc419953df83960ada9eec4b717c14f6e0f581b4a7b318d427b8274a3231a5c8c99190a7af) (ReplayFast.packedGroup 6 0x4e1c9268e81046a0b0c92e82e5260e1854a4091da9d232aa411d89969d031ab4acf869b0d3a0bd474081431d2252cc96891fd022e53b4ad495a6ab5738bc0bb8ed89c0b05b40b78e04ab4f380cad355a98306054412481ad051553b6acf82f50d5a1a6c34e8e8102863a44968811723fa52cc16f81470406041c70195a709ae054ca76807100b6018c0f181e903e2065c875821d0a324bdc2cf8337154a554c7c58e9f9d36105c74f55a79d9e05dc71055a5836e46e2701c16d02de380aac9c14325a2041c16f81470d3a080c356867f29da058c02d806303c607a40f882112212065c8619111004e18fc18985069dc302940b14e9182860bd47488e3f1dc2564c85cc153244606b410a4e9185863b82740d2092416099c307861f04d20b0c74092d121aa041c08b8e912b42135c21f94ed02c201c40f481f1014a084428c8505066e554c5528f8b2172568e0b98e829f173c6c20c82731f15568678781731d9d3c6e7a784d71fb610647ee4e91a41209a490592d1020e05e40ae4aa595522ab453d8a6d0f9a2a92740c2c31d023d1c26b8181020e3a42740c2c31e3537d674081771be9567e101924d24ba0b94a6e82691f620b0c96891fd1c92045c0bb8ee8ab3b10647f24fb185863ec2ac9d3312b2a47ec70f4e3fab264cc408b806702de47ec71f5593ab263804aca91faab37045c899c06723f53b362d691329c3f3b340bb8e1e9c0305b40b78e00ab3305b47714ee1ab323b84ac981771e8e38fc0c191faab3350bc08b812b1d21565e0dd954eab2b01a403382c8ab2705b4770559188ea11dc30f858105cd3c6e0b48f1aa12f18f484b558f9966563664f8525195132b62958cac9d67107c759422b84561acaac5c723053556262738653037652faac3c0fd02f2058a9bec633064e4df4ab6c3fb2ad908ae11582030b4649a4a4686951942183c173958717ae55bc8975587827e25c4101941324ce31dc1fd8483070611bc3c395718f461d6c8fb422ba4d208aa9b3c58726cd55b61c1846e9f6b3a441808e871eb210647ab4e919f6e3ed420c8e909d2f3a5c7ed841b1fad4c1e7ea8fb106023d426a9c649260e53ca115c2030b46523434a860f05ce08ac11a92d12282052c0a1810723fa55bcab694ed00e207c419b8d532ae22f6c1938fec9aa714ac801852b1aa61f0c3bf9365083e3a8aa76d0ef29d955b6ab68a18aadf50cc875556daade394c0558c0ea86707a410782492866037c1da4d578b0e14ac7cd93648457080c2d186950c1e0b9c09f948d2826443410d8199052a475c8979267014247ec1158d57047628ac4eb8a0525f3120cab64d578b0e4be46ab832717b6275c9b4c52b0b5e4da27cdc79b0b9d355e2c392f909fa1dfc3e18d531f860cdc9fe8fb69aa7161cab8852b0b9e16bc4eb8483140908ae50c8bcb2ade31a411d85af0b16355c7cd8e430456354aac2c6d30f394df69be84fcab074cc408b8105051d55ce6538bdd232a55caac0c3130b0555fe2b4957d8aea0ecaabdc313066955e60f782c8aaef3a5c20f84191fae3f6c1b98332aaeb357c0cc90dcaadb18cc2c3852b07f60c9c1c1956d09f155ce19384831f8555c663d848317b555be6348483179555b69be846eaad716bc2e7555f8e3209da778ce5d1eca05ac7784d5387f6120c1c18d532abd425e2ce8503212e14120d5c1ab004d341e33a8d072abd4dc69b88502aad30c4c19742e385fe0b8a7dec0530ed60f62749cfbf1d2610647de55678c8e112c3345565826e041aab1c04b068e009aab0d2d12281557e876846eaabb148c658555b8eee1efa7ffcfb51ffe172c7fb555982620462a8cd51908e535ce6b98d6f0da5555e2938c9caaab023c04183b8aaa73ff4750841b1fd94ef61fd846e9e4f518c281836f27793a1679384191d09129663d8c21094a3142aa8d0cb21ca11129ded3bd0a96140aaa7c6450b52149c288921f0ccd55361da83b90072444aaa5c39f000955269c494d2a6c319d41fd87ce8f9b18a43e650978356425a9aac52b0c4e161c9aa93cb046a20049b082168e4f0a64116870b0e4d470e2de85ed238646aaaa3c5992a5e492e100924aaa8b04bc08c554384764d52aa0d207016a0224173553f8c5a54f49c494f2aa7b14ac2b1553b8c9e41f485190fb0aba43a2a9cd1c90fd6428c83e862d0b1a48bc16c85ff0aba43eaa9bc2350be154d62c6862d09f5445e30f825f222e11e2a99c6430c4a1cfc39e86c120fa4c3434245638b5e158aa98c59907c6029487583b9034e444aa97d529279a11d423b840b2a5b0e4c013552b838e065aa94c409072211caa93c38d014a16941dd55238406096c87581a72a45549601b8063006a0184164828aaa47080c89790eb0b4a07a4124803700ae456ca51552180c600dca8fd30105195476012831929c9546e0d38196aa33186c2c1551782f213728fac3e3014a375c1da91f521d554562d280a5043608540b18dd7035a0414858c3e521615446a8895138c3e11caa88c47708e61834204828d034e4f32a83c6432a0d543e2cc950d8406085aa85c28b2a13083c0b155078a56541698793ca8f3f16543cf86070d19540e9fe950183e615329aac5ab0b0e4f2c2959354a9ff4b0c2bb94dca9fb0bb40fb91c9229e43a23fcc1bb0ff253ee29291cea9f30bb434287eb2146193c874855d246d53de91b94cd8fd6)))) (q (q (ReplayFast.packedGroup 6 0x536c5b84bc9aa9e2dda38ac7151766319ca6d8afa8e2b18a433b83fb1792120c97c956d161e1e2c3c482510c92454c38a85610f89545601b80330429536e314832729e64e4e9b19364a267053c075816297932f245688d5389ca19dc1288d5292cf08ac8998966a6d712b460d52b7895a279a92ac3fb0282120c1c194db210139060db85189a0f02ac59f496b8e26570428249678d5a1abc78e896717b225d44b98b81196647b42c595b71c8231e492a8ca292cf3c74356936b12ce4adc6838837106a2754adb8a03028225aa95bcf1d0d5e1ab44b6896917aa56dc7208c75193e163c92ac3272b3d3c76052912d2726057a683c5af26d6259c3568e411a0e11dc2b68581282656dc46293691299390633d84eb0b3e18f4937928f03660dd410a94ad248e02849b780af05ee39040ba8f1c9a0f16bc0fb86ad0d5e570cad183fb257a050468384ad07062e524b3c6af0d5a259c5128837106a56dc501814112d654544ea496b8b164be42418383142e55b493781b30f0e0c7c92a49678d5e1ab411d896d12d256dc63a89672a2a2f524b3c1410476259c4b58237047218a413584832ada1e143c5878d22a64aac2ff82530cce19a4290845308aa4a3c36492b70de2163c3db937cab6f11dca9781a72669567e33b848307060504acf956d03321e1c92ac2150eb649529b5c6af0d5a227444f8b7d138247842d7936b2a2b0294a8a912d272713646eb536b913e2274314867b165a56d42c584eb0c7a49bc94781b326d6148410282010b9e4e4c3e18abf0f1a534a899c22b226556c6ada9481a4de4a3c95483152b8144ce35686af22662e046598a2903ee16bca40559b8e621c2c9408c1ea9031ab44b98975290254bc12e95b0a9031ab45c086770d5e32cc09f8c792b3652045ec95c31946120c1c184e51da156d6adc8b2ca26744cca9486ad0d5e56dcada95bb2b8f02941c69527042a48fc0d995bf87be0ccaaddc23b0b5e54a431495bb2b7e5716937928f2b830dd419755bfab8607dc11d95c12b7d570e2c585871791570611d873121461c2c39e949102de0c22adfc1f70b5e04fc16e90e70bfe4e2cadec5210a56149c4a68949161e326c9e6865b0b82527aaddc89d113e2cb4a97820126d656e69b48b70ab6b54a40a48837106a56d2adbd529029225b44b495b5a79a52a4ad8c1a7266a085423981550c1a0a4a8f0cb7d04762702899d1e10d5a1abc899959ba25a160410295990206053a899c13f290244ccad15481a4de4a3c9b58375040a0cbc960c023029d44ce899959b0e7e0c0c95b94812ada4be43c58b7d144a454c960559b8f061cb4ab690af1659478635686af2b361604102814f01ee03ac951959923c2568aaccd23f09b23b82951c63d254547861fd959b040a053c078813f0d5e1ab489995b123c21554237878b0e8a566418455b18d5a1abc95b91e10b0e163c5ea52bd890656c495e55b3842a56be0aa828aa57b18a42418b2d179227545ea85af0a56355c2e784170f861f043c6872d257a1992acdd36b0d5e1ab4ad7821b014a028404e81532b4647ec0a780f12b3644ce24191332b632f242c38bd4ab5f1abc35685850b4a4784ad155ad86023db2ad1cc6718ea280c5d995a18b5e08ec9b4c3271aad47868f0813f22664da40cc8215014202740a991fb029e03c4acdd5ab060256629b4c6292b36567c5e489d526d22f52acfc3832ada4df43c3878b16e2327c50b91530b5e07dc95586010f41566e95b937d2903275411d8bd4a56f327c11d8a16a32b55b48b8c4ad172944ce3148483179227545ea85af047614ac876cd570b9e42fe20b87c321731e3433750898b2e42fa7ffc48326f93fd632492b69f6b04bca294e238a4214e47114f5398a63d0e32e91aa9e370b948449208845708ac35786b1130625fc9338ef198fa3b8e2568c229daf02ac6114ed585864e1c15282a31de23b547a58e4302d63b8a76ac3011c5e08947a14ed1a1da55b2740c1550439388e333864519610a061418281032e443a19ec1a7043908ae11586ad04063a0411a94810d361a7417a913324164dac8978143067a565499891fb0e6e42e411a8e851c4637d2742c15505060852711ce23027a0b2403883371c4e107cad54e279c4e05dc76a4e239baa1064ad54dd59dae05dc71647519c4605dc76847378602381219ed20b028608d4897820326d609ac1668e851baa135c26c81830302054c0a891fb022e0854acd84bb1e363fac17993c522e20cdc19a87370e720d4c18587470ea23d4c7fe8ff9067a3fd27a9c23508323fdc6ef8fff01960e7c1ee4dd5846a44bc101936b2416096c135867f059a3d3c68c82f30e721b6c7da8e8702aa3d6410a8dd50512030c04d8621074246547a94fb59e9e08d407e8fb4a9db03c49985133846a3a44161831302860b7c74294ed02a2436408391332b4d53b60a1912f058619fca7684d7030606040a991db23f6045c696859f0c7e18848ca8feb2b373a0c0bb8df6a9db0b0c7a78fb59f6a058ca1780a11f1747ecad34e85860205b40b78ee72b36391a189c235225e48241348f210626436408381332b410c4e90482690c3a53b426b81812b22058408b809d1d0a568c78d82731fd60c4c86182131f163e32189c31307293faeaa98419083e3faa742ce851e4953b60ac8f0f014202740ba80b11c413c861808f20a903) (ReplayFast.packedGroup 6 0x19448c242d38e5e0b4c87450dd8b0e14aca0094f49cd3029439c8e689fd707dc11d91a505a93e76273864526c106e6324862909ca163c19387cf0da652fc9c1873f0fba1d5c0dc85bb061219a498b83a29d3f13942c794bf044e4e0a004c6f700113a46290928e9ca3097495e4df787f616bc0fb86770b163b4458c85fb0c021ca2556c5c11497195c28c42f383ea1e8204cc22b01320bca4b4c0eb020d0bce35786ad05e62e045568c1f145247b40fb9439236a4a02302c2eb12ce0c0c12094e1049e18a452542d385d6259c1818241154a1924a70824f0cee18a42b082d30c0a437439187dd0e3e25a2552d4e105d6093c314896724ea0c0c397824114971c6c392878d237e25a613b80ff033d1ca633b87850f1646148a9856105b91046175824f0c5219244b3830502ca0a6c39187290e5a1c643f290e904ee19a420882d292cf1924175824f0cee1d0439f88590e5a158487448598c524e3a0cfc64929a6067c8dc42f3949618a435786ad05e625a411a92d12282259c09f814110b24c8c74f8a2521a63a4242cc65b10b2215c54490d308ea54bc552861f0816071c08c82b692cf08d44b382eb234a0b5a4b3d2d110b2215c4b38a892a5e00840839529132e29b43f780ab1ca637dc259841f083229ec7258e5129e22a761b9832e92d318a435786ad12d204fc0a08a9d1d3e434c7488c4b0966306a748d4e11d2220dc41a89f5033254bc32393670352285a54eca8921a629ec2598a6c92d319dc31486af0d5a3e7454e824f05d60b5c397871b0f1a46fc13b81991d2225b44b4952f0402098ca958ca909ce19149c691849d23538441b88352a5e080413181972a5606dcaa78a1e953b2aa442c8857132e3a442d7952f040244b452d9369153a167c0d482169f3b1abc3568f9d05d60b5c851873d06063a7c7d8c4ad13ce08ec60d4f9d9512259e2568a6c85e71abc35682f705863e744b382f31e4645340a08a0326462a227cecbc91d213a7e63a94e114052f261758fd494973a7c11a86ad14961abc5be92d1138245042d78bc90d5a08d431482f7157e3594126864905e63c8c8a68b5b26c21c8c39f829b02ca0c22179d1fd05e6135c0a88fe51fce106474c4efb890605cc14d87231ade4d82768c4832ad93a7e35686af16fa27048f085af12ce2f265e48e9f16b52f2644f889d0c5254bc1008bc903522dc4ada8d57063e549a5e4c263032e54ac0db8bc89d3f12b459f496785ee3ec204cc96704560262683d3b9290132ce2d280a521d6504c0af81610366069c26c8103247e0ed41c5911312eb017419947398302041477047159fd63a7caa94281870e11ba04cc6ad013208d4357867b0e2a25d44b98cb3145216bc0fb82810ff62f642c587390cb60964a408ca309ca341c63c914d283254bc23a81a70c1a0a32683c67702822c6239cc2f70e72453490d42818d5a28a40fb8677046a04fc8fe87390502196c09f86af0d5a32cc51485af12e625d433d8bd90b16520465184e5064e2c6463c8bd52a520cd47ce8c1e97ab5064a979511034e56bc8ca4b1989060e0c7684739945207dc58c959b21cd1c5633d87150cb61abc68387fb29021ab404c86770e7228945ea8c9f03ee13942c7936b18ea45344b4896d2a5e008477d47398cf61c5432d86af1a0e1feca4086ad013208d48ea914d0e714756683871504b2196c35792d123aa11dca0c84750ada1604306840b28260a34a7281a7056e0124a9751d58d5a19ec38a865b0d5e341c3fd9481013208d439cd5a302821ce2683c67b0e2a196c140948123fa1ab404c86770d5e341c64f8a2517aa13942c781f7064e4dac63a81451df654a419a8f9d18353bee51282590cb64b44a0c94e5056e06dc94c8c1a8503096432d86af25a2029414091d50a8a39a62d2857726864edca098e688503029412c865b0d5e4b4433d8281240656a4a85803502063bec0a7838d2a52549c9f0923e9df71694009808d2aaa4edc734c1ad21610a06052825903de0a8c124805f00ae060c06f8ee1247e375c08185790501341e8fe813f0e2a196c14b86af25a21ab411a867b2902341c39c95a3028a54a42a286fb2b7a15d4a0a907b1cd204640bb8efa9a0f19ec38a865b290247f435792d10d5a341c0a294192b525394ad34edb9c6205dc76d54e584b2011c156811920f615b42c094132a3654baa0cc25903de0a8c124805f00ae54bc95ec2012a35341e09f82352b461ce695e87391a0d46562b6858104391ce6ae1919528321ce2683c9d525f2285a39cc5af095a173c2958c0c8e2b026417b86af0d5a1ce48a687150ff702940af84d90306375c12481ad276d1c5696895790cee1fec38a4739a3fa4b44abc95a905e73d440b78e4881331abc3568b7d138216bc44f889d170208d433d8d070132196cad880a52772057c5b884d91aae0c7c1da4099a5a209ac17b95791faa3c8c17987390db653941cb80a51bb601e404c54e5a5a255e4acf87fba4de4a3c90195c528c60cac3fd825d29c9341e5be89c10b5e227c44e8b81046a19ec683865b2b624ee459f8b711aae0c7ca9384ad16b5341e8fe89c125a20bdcabc8d071c915606275859f24de5604ae2521b828231e238ad21b162a2bec0a08714a43718a412886492b7231d45ea8c9f07f60504241956d09ca486aadcc71502822ecca6d8c66ab3f2e045be8abf165a)) (q (ReplayFast.packedGroup 6 0x80ca6e82e524120b0c34e824b26f24e0c178831306054e0e2568a2ea6f31c943248173053527363178589090a1a0c3f587810fe20fec768846f0abe0e1c58e8671040653745618ff5149d08ae55994cb157106e63178589090a1a0c3f8878d0fe61e8c33d81b9027e482c11589af299626e431e928f0b3e148484594d3133508ae09f920b0c5e162424286830fe61e4ca9e8563047616bc29085d1251e2c941e78b36837318bc2c484850d061fac3c087f30f260fec768846f0aca156c0dc89af2a7a158c7488b2483731fc43c687f30cf6080c92694dd0d361a74ac081b9133a53cc4e641b98f261c2ca9e8563047608b42908527036e14645e14099813206e411586b1197114161c685a5014a549c91f83e507be4924a9795290666183410081a9043214140f88248a54f06a4199475d87be54a4199465189ce1942115c09903721d7465a822b270632e2115c22b013206e45c1875d17b64a9c5158aaf0b1616bca1c87310f2617441e78c20a54f02640dc823b145546d685192a69f873b4439a82d69f370f3ca4e47f98c66162c7cd810c8b8f0c9c31984e50706120c2c587a30eb61e8408685c707451d7693480990d6506e60dc8fc30b421ac411580990eba46d415c95530ff2168415c82352a214a66052923f1bae0ed410c838b2651495607e84229fdb07dc16c4fc38372026435983e3247e308c1c68f53895a31f26acc0a51bae44b2513c1650535259e0fb9254859f4de474f41b9845602643ae91b5059e06e435892692aa61fe69918a2683730264115875d236a06e4aa982cf264628b23e2c2eb12ce0c0a0dcc22b01321d748da8a2d03ee1acc2cc82cf17ba06e433b87c50bb2178c2f3928f0ff2329a5e4c77108491fe65ee858f064e18a43fc8c7d17921f8c3d1870b09f21494658865f238616ec6114bc9930625fc9c984e918a632c433091ab12fb071ca9747f997ba163c19384e509060e0c3fc8cb10b6a13a43c686d08ff3197c8d58517038e518c81894bd1fd91f1604c86b3059e2f740dc859904b2260cab387c517ba329c1938599130625fc24195731f7e35547db8d591f860a9c15e82bf26ee512c8c494ad0bd906e604c822b0eba46d458d82510c921acc33b82f9145a07dc0dc8c7d2a8e178c9478ca709ca163c3fc8cb112fa0fe4629865d253125f632486290da652fc3ed81b727263d4a0dcc6b312fa26041fd848307063efc0dc85e3251e329a167c22b01321d748da82cf2aa62f243588bd7046a4e32ab6c199237d4e362d1948d0d2a32843038a270b1e0c9c272896f12e20bac12786770c5250e49fa87310e5e428c07e87a30ee21e3442c873d09f213f49c984e90bfa198c182852103323134655842102f2085ca568517090605741008347279a31da5e4c099179228b2711ccb11f3a1f725e4c0990d6616645e48bdd130625fc115875d236a0b3caa982eb046a19dc31481f728721cc439787a30e361e348df93930332314c330938d194e388c282860d24aa31f423995290aea4b329c6c62909ca0c9c2c784f909d214846589299a35606dc94c8c2297930264115875d236a0b3caa982c317914b362cc94af07ce54bc19781a90a0d2f2617c8bc8859f49a41674f7388061882167c099059e28b274fc48325990b3e04c86b3046a08ac3ae91b503ee0b3c3e2925517b90b3e04c82351d3e09644c186b30b32559c653822b0eba46d418082cf0f8b4e3463e42cf97ba163c193862909063dcc3e284f9059e1e743c08ed0aacf18f4937928f03664a8c901942d06ea085405090c88f8b07dc31483270b1e13e43ce90a30f893dce5ee8521251e329c1938525196216f432f94af0a2e1364a318f72aaab0594182555395621ac45554e9fa4d208ac04c82f9046a1d748da86770c522f7458d8a2d0c9209440fb954718fa120c74f900eaa8f1acc9c6c98312fe551a74fcb1b07f6120c1c18fe72b5a3a7c9118ca703e64a3a8dacb850d622dfa3aed1b501324e343ae543784ca009aa19c6290fd14e362e286b327071684a4680a52a2250cc968956f232a375cacc83bb06e20f940839437289d1d769c691b50eba02642e286b32aa653849c15553933229742d79369291a2a7aaa7c167060d546e32f851ca72718a4ab3538d81321714359938d046a46d4a88471f8c521c7a7cec6291f391c76314871d04ee106420f93930cdd1c76314871caa231684a4680a5225a08542c0820107765664a1b81b4aa1716b48f054f58836527238fc71b0f1a09dc20c866e8e3b1c7438f87a30fca4d94a72c4170cdd532e1939364a71b02642e2938d0d654e3e09f90d2a71b08ec9c1c9d7291a286487689e8a62f0ccc1da52bd8b420ae295dc31f01fa10923f4c6470fd1486e036854ca3db161c29585cca3c30f3c2e6475d8132171435985a304561d745ae948d0d2a2dcc3068b4121da492459750ed8b5a14ac2c38327079e4d943cdc79b0b991d7611580990b8a1acc87685a30c5252345b985870a561d7459780a523c22d042d68d570b9e0c7c3e183bb0efe4aec8ca475d8b0e0fec3148383064e4be49b2813f0f4a1d743ba83a9084a024c07e8160a1db18a4a468b730b0e14ac5a085ad21da478611d89c2a1170964937928f2902480ca16865f21154756a658ed08e531ca4397846f0abe46128dac0990b8a49a435951a58282439e3948ed08ca3) (q (ReplayFast.packedGroup 6 0x8ac2e842318b52149c2e6822b879648fa051c0a3033e18bc11587f30fe21e4c3c69553046227f42e093af134508c610194df2a7a158c29094dd097108ae101933729ba21a45188e692a45067e0a593b08147192431780a304561d243f887f70e361c943c6874529e6534c334852108aa0eac1818241033e08c41894749a66e08c44fe898b08671704a91422b8b1216a429395530fc61e4c93e85ce81470a5ca9f95970e92537c29082030b4a504c118822b09da170432b851921fa47cc86391950146085a118c2030b4a19ec1c692492a32187c34e82e08457318448993b91505048e0dc8099024610cc11589af0c5e08c4aa9822b1376162424786830fe61e8ca65899b136a202c4dc880d2a5e080413181a92a5508ae11893930cf618bc11d85af29be08ac58f8ab3147a1964a408b250a56355c3378417220908aea6f85af047618bc11895530b12123c9b48683220a1fcc29087a30f26291c9bc85c10cae14649478049045622444be8b5288671624317820308661fcc3f887930f1a554c3a58769133a0bd437d89ce8ed354f445b474b8b12080c21987f30f46532c247862f0fe21e34aa987f70e8a1c6c3b887930eb61d2c2ff88b70ed219bc3c893af0b4e47844f04791891e080c2c4867b0c5e26a44d385c12b0226144cf82f104ee0f3ca7a47698c8217f431785210cc6108418f87690b8214649d791f30f2122de101856329be1484a6e838909711d2eaa986690cce111c290874b0ed2170432b85190a2e4ebc8f994630f23269c3c7c59f0a0d1da64d4876384c20bd492e474b8b122732384c3cb09b912e6518928f15e510ce3178683091e5374563886310ca499a091c1b902460a5c04c862f0462554c21980990c5e162434187f10e4a1924334844729a61484a799553272612e48dc419f849a067c13a44b98b124e0a219c48f164e0a7617b86fa8463162431787e30fba1e4c3608683266e123c5908a3d2a525714592953d135d048e0dc82310c9202642c4862f053a1a0c3f8878d2726554ca7994d30cd214d429b845526a2026429083ab0c5e162434187f70e8a048c18143ab85e20c4c1c4c14b2b210c4e4c5928f13f5048e29080990b1209042e580990c5e1a0c3f9875b062608d43f88725052e12ec09184b906fe0e9c0498203042a086c8f985690b3e292c5084313806200ac1d541238f221e3c09186ce853b123c9a84231813218bc3a485370a6a1484acb85af047619242c484bb06261a0c3f987f10fee1c2c3c987710e4a1e343a285d1272619a418484550462032431783cf0711048e091804105390e2625c878f02da0a6c14e860300824f2436642318866170432b8519046206dc0b5829c8627123c31787490a42565c2d7823b0b120c4c1c487430e161e4c2e883c3046210ca1c4d59704760c2438484328627123c31794df0476192418983890fb61f9430187210e8a0a6c0b683088e9355242b147098cae17040bc85af0c92148428c81b70e1217443e1872502da0a72384c3cb07861374118844724ae1c22219cbad117622e49334389891e537c31795970b5e08ec324858906261f8c3f287930e8a158c2e883090a6a14dc1c443138626293a1c4c3cb0a4212ec0bc80c909ba0f6422387670ec619a43a487e30fb612e4385876902da05bc0bd8433046222dc99e41b983721d2c1c44a4796d64a3c5234389871212b44d853c9805a00c42124389813218bc2c484850d0612ec1c487f70e8a1d3611d887e86531d9c3a683288463170432b82310a3121fe0b48308871318bc2c484850d061fac3c083fb08de15941be855b07120e1c31783972792162434187f10f1a1dc43f987932a2e52f488285cd0cde08fc120845308aa0f643b39547084a00b443f5547806221fe43f86cca97b14aca5e55178c5e16243418d7384761fdc3a287f30e1654423a5c1b92a8e02643a5813f090a0fec6b992d52a2e55ce256899eaa2f04fc31785890d061fdc3a287f10ee21fcc3c985630476198c184842302f203f40ae4d73827e18bc2c484850d061fac1fd8203225e35cca6e94b28e9706e4aa380990c5e162424286830fd61e041fd84bb08de15941be855b07120e1c3a553c98b121a0c3f8878d0fe61e4c3d785270c8a143c88285cd0cca09049e4474b8b4a0e5c31785890d061fdc3a287f10f1a1dc43f987930e16554ca8b95732a7a158c11d85350cc6174421083290e961d941ec817d061155ce4f093af218613b44d45517aaa6199c2959516aaa7149c3228666aa8f06e404c862f0b12121434187f10f1a0feca7994d30a4e554caa351b9936626ec4dc86590b82146494791b8aaa7554c3178589090a1a0c3f8878d0c9219a422394d30a4e14849c994f30e4a4e0c4d989bb101a202c4dc86590b8214649dc91b9836e46e44c35553827e192414b862f0b12121434187eb07f6482c1618d73a412092c6b955478b121a0c3fb87450fd61e043f9870b08de15941be855b070e545ea8b94bda97a26c2a8bc23b2a230c240b7822ea97b278487e90f909da28429c1c7f70e8a1fcc3c989cd847616bc2e883090796545a189d4f329a614849478b8c837302640dc89cd06264e0c51e94df135d4e0e3178589090a1a0c3fb87450fe61e4c9c182f1271b05a418253838b124de64c3823b0b5e17441e78a3e862704fc3178589090a1a0c3fb87450fe2) (ReplayFast.packedGroup 6 0x20740be81fb147250cc55194f1102e14120fdca39150505f632d881d0cf60e5ca65831303f61484a19817d103254ba40ec0490096147a40cc063006e00cc02f8823102e09242cf907b0b0208620fdc20104c6071ca958e51033206a48df898e82fb206440f881b103a27ec683898b049e46fc13b8305060619bc16a812502fa08fc22981fb22e50c4e32d85190a2e01240e39463062654bc01b878f10450c4e4fd83130b3e55b42834aa389da203c40889c72a5e100c1008263038e54ac3108e51035218fa541c7f30e161fac85187f70e8a26743c989c913b616b452cc5cf0b9a08d41e58d5894731fcc38587eb21461fdc3a2899d0cb6148429585190092071c51c952f0072549c4074a3994720c4a4e7c0a301320bb431785890d0a1fcc38587eb21461fdc3a2899d0cf612e432d89cd0f46292c4fe8827105214144e794cb1422341c51c899094970bb44d0c62f0b121a144d087f0949327f441388290a0a273a4d0c78d2aa5267611d85af1fda553c97944b994920264051899d0c5e0bb42c486850fe61e4c3f590a313c212e43f8878d0df6292c2ba89a120f6268a525c62f05da162434287f10f1a1fcc3c987eb2146278425c86fb0d5219644d044b985da3fb425c813f2299267604c862f133a028a4d0c9a91342149ca194a498146291e16682f694731fdc3a287eb2146289a25cc58929d6158ca9e85210971289e9c682d693c31fdc3a287eb21461fc4392864904a249d45138304939b18bc4cec2ed0b12246634287eb21461e0448ac485215d061e32493048147028c0c38b7b12ca258c93387b798e60a762568c18830f028c04c818705391e4618f8506853b1e4444a88970cf618bc34085052a5e2ca400e84f10402123c2c886830fe61fc43d1878d053a196c13187b727262d24201907b0c4218fc0d48197122a15d42a24915967626f405a80ab0546394a3dbc895112e341c7288b6d038e04342928b74853b2aec3db829d16e91e463c88b568f6f139c31786710f6e292445bc2f110d21fc434347b78f6e1fc43c694d309d214849478b6c8f6f225444b868324a216445b693b916511e462568b3a830f028c04c818707121e443db924d052e0b0c926925d049622dc3248671122a0bc46af8868922b18bc3388a8507f635948c248b78e8222dc1788302916f2a142568a688f231e443db428187f60a023dbd387146d1e463c88235249a0a5c16187b690d3192448c47b7a49a44bc52b82f11fa91e4611a87910c5e164434187f10fd61e04926867124ba0b949c3824b027e28dc1618ed10c922a141788d6510b1061e1c480a3030e08e64ff84ad13c508de242862f0b221a0c3f587f70f021d14434418785ea28dc32480990c5e26743f587f70f021d140c3830306120bc40bc8239046e22dc897423984061edc90581431c7e4b44a5991fd022e380a0c3c235030e44bc11bcbaf095a2e420c3c2370472026434e82f5146e18bc4ce87f10f1a534c29087eb0f021fcc3d787a30d3619c42c88915146e19243c6866908aa114c9c982030cf6061c16187b71abe24661268858830f08d4a8a826b030d24562c88237047208d417a8a370c9218bc4ce87f10f1a19a422a845329a614849c987eb0f021fcc3d787a30d3a1a6c101867b05e254540c387b7946e0b0c5428ed1027e4b2477d4187872e080c9059581027e051c0a18ed1122a24646158c630d9253ec19386f118d613f43db8517030e558a4cec2f50d3a080c33d862f133a08d4a5989cd0d06494434385570a9e1644178898513c21c2c3a1830902f222de34e80a52a4622da4f0c22f0156548c53449cd891e12145d78bf50fde548c0558a8505e2391a4cec2030c5e1e4434192510d0e1644178912f130b295cac08bc48f23123c242912f175d028e04c80a30f2226fc2d7823b130a226c44c85890c5e267434187f30f2617442828b2b079e2cf24cec89b1132123c2828b2a930b1e4445ccb59095a2cf243fc13f24151e461c4879110fe1d8c57c487f840618bc43f8bb11172493454382f1266e1fc438d899c91731a7450094df2a462a1a43fc5890c5e123c34187f30f261624500823b0b5e17441e78bf690d321fc76847918c5e162424286830fee1d144348791117227349c38984939b49349c38a3891730bd44c288b88f2318bc2c484850d061fac3c08791139a0fec4f092d5027e3b442378387172527865678ed1027e0b924e6c2f514722616a6f89aa90d321a4101862f0b12121434187f10e362614178899da63a0664875498590d218bc2c484850d061fdc3a287f107f619c445c924d0df62a8c944824b24b922e634e88b92a46265245cc69d04760c240bc9523014a44bc45bd59302bd21a6242862f0b121a0c3c887f70e8a1fac3c0886929be1e644e9888782d23b42434ca591da21d344ca47918fd61e041fd920b027e3b4423789d30aca156c6b9476983220ada3a5c191039508c651f928f166d08ae5a987a3299506e632c93a082470bd492640a38372026409180a30e964924205876904564e249c9422b8b1254a41c685a50cf608c411589bb0b8254641028201101a202c0134769a9e2221444185048e9726d43a587f30f2654f42b18b530a424a3ca6f8a428e9716bc11d88890b1218bc3419337075654f429590bf1aad1d2610093cc8757221c52193b916a508ae2c4823b0b5e))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc237837d07720ecc0a9831f09ba111c2104975922a0984051920912c7050c7c383e30406029491f920f2a620ed41c58974922b028c04c86af1c06121416182ff1fcd157e17f925c8503028c35780991ab2157c4b18915165e2ed43178a5d05e21a1c3f5878104c2482409f8280922b258c2af809901461abc6ac862f0b221a0c3fb8745122a2d7454582f118613b56097914098630c141818179046a09842cc82032412086c0a38a05014202c476a8fdc922b026431780a30d5e35642c886830fee1d143f5878112c630c452682f1122930c604c80a30d5e35642af809904c218bc2c886830fd61e04a6c8ed092c7157c04c80a30d5e35644b18b2f176a19fc46488c704b24934905813f05021e243fa92511796480c1538d0685030a045cb4963813218bc05186af1ab2164434187f10f1a1fcc3ad87a30abe258c63d8b5d0406166433f8923124a09649c98c310cc2341c63491f709d20df463885bd2945258e04c80a30d5e35644e6862f0dc7164434187eb0f021b8a443d28f0bc6559a371c87f1da1157e05186af0dc602646ac862f0ce23bec34387f10fd61fdc39287810e8a0c144438bdb176a2b4c52e864910d209342af829b02ca28e2443c09901461abc31786870fee1d1418287eb0f020b0c4b1888715f9258e04c862f0d0e1fc405186af0ce2258c63d8a8b1ade21a24b1c0990c5e258c3434efb9ab218bc1788aaf149a28ec5458a5d0b32080c32483830b221a0c3f987f10fd61e8c3ad878d0f0247dc9c986670cd23b4454f8a7d0a42111c09f92090c1e432ca3185028dc7026405186af1ab218bc7018b8316ba2cbc56085910c921a0c3f987f10eb61dc43c694d30cd20d9c22a85210b220fec45088a504d618bc9478b73064e14cc74f94a7084a03143714e5d895a2e5a71fc521046a17b2701c0a30d5e05f26b9d0df24a13566247848517692f561dc95bf07752b3e56785790c412f4e0cc820321d52cae1768818959f097488b4aa394ae1e82541d4a90c41295e2b0860105a9292e17689189493069c0134a39890a4ef2511c25b05cd27861cb95292b8a0cd45b983272061273e193949c939b12b45a049938fd61e04443498582de39724b2c13f0501258e3fb87450fd61e0448ac88706091d261fd846f0aca5442282c4dd02ba111c92a40a381321a0405186b282fb0bfc92640a38132028c0be874905da18bc28286870fe61fac85181fb18e6288c176867103ee3fb416a813f0c024ec45e9859108ee0df43d085bb183114164b28963091e12145e9850518e5214e1bf87a08e9320a448a8749105a20ac4ff82ed0a0a54bc4e8848f210a1fac8518853027e434c4f884b313c5214e416882b05ae264c72881a71e56403c1518bd52b651fee19392928e930bb40fb862f0e921a1c3f590a305aa0954129824b0c02180c7f6813f28721fc43b887f3105224543ad87a30cb619ec33887fb229a4ec44c2952908ee16442b6837d0b021e842dd8a692b8a47dc60447fb8c5e26443fd858d0dcf043419385330842109427e84550dcd1d2641489150e9215142ba86fb091e196c176867b10a61fac85194391fda04fc8a687fa90a7123c1768671265647242a88853049e50e4397878d10b24e4c3228c6b20f6310a3a4c48f03ee20a448a82ed0d3a1d243f590a328723fb416a813f049626163fd952908ea4ec423b860d081622fc45e8a570726009cadb81a728320a323fdcbaf0ff62a123a4c48f1052245432d82ed0cf619c499591c90b0a153c2a889850e621cbc385878d03ee214c127871f272621642908645139a54a44e7838d29e24ec4a8c88fd11f61d224e7c8bf117a2f34a4f952e939b31ac28c8bf5036e2656055823290a72644a948995071a48fca9383e50072141402d88530492571a4cac8bf117a295c6838bc4930b0bb48e4848f28723fb409f865b0cf626449d884770b0226124c8c91712362a146838c62922b0bb431789150d0e0c4c51b4915946e21c6176887113c2155c995487185da18bc324825121d22784397932b0f1a154c207866890530bb4317881f890a206640c86868ff71fec78e44b98b761e820bec099014605f425c465585da162434287f70e8a1fac85186550fe51f661df850e897312e44e6862f05da162434287f70e8a1fac85187f30caa20bc4188a012a5214144e9848f0fb204fc86989f3096627923ecc9d3106220bc32d867b05ae26546838a15066a423a32ac70b133912e631782ed0b121a143fb87450972273440f89ab139a18bc17685890d0a1fac85187f70e8a12e493a813f04a2280423a90d307ee27cc32a87d8903f123c40f886f10e22be42828ace903f18bc17685890d0a1fac851825124ea43a40fa8561027e123c31785890d0a1fc438d8671103e461432a8915105205a43cc4915a762434c5d14829976232cc543481f87ee105423a8bb1196609dc543481983f61faa25cc2ed04760c0a189c2ed13c105f605184b902fa0c4c04c862f05da162434287eb03f61fcc38590a30fee1d144ce86fb14962922189c0990c5e0bb42c486850fe61e8ca6587eb03f61c2c85187f70e8a267432d867b0df6292c50889fd104e20a4683914d132204fc16b41fba1461e04176891482fb026433d80a30972196c4e6869d0c5e0bb42c486850fee1d143f590a30fe21e3438d87f30e161e8c340899d139e) (ReplayFast.packedGroup 6 0xe0c241892d125e19ec7e18ed115221e1c31d908b26de1e8c3ad8c81080a101c8b091f68f7f19ec3cb81410f7d140ea1c85030e5d1efe2d1848307f618a47e18ed115221e1431d908b0ee2320419384208f2f18a48738b008e0b1f043df87cb0e5a1c143a2899c8ab705046fb4411813208ac35d867b0b461044228848907aa125c2ad86e70f2e18e484587c913160bac6b147c987aa1224228858b0f921e523cbc3d5154a1e5c8ba4aa58b161e4c4fd879584763c72373c48908a218a4a65852b0dce1e8c2fe87e30cc9156e24b855b07aa122422891750c521e5c3ca87a30f1a532c85f8af28823026435d85a3045619ec86e8411154a315431c908b14fe53844fc4aa5a1da2fba208caf124d229fc2088aa4a1bb026435d85a3045619ec86e914d0c72422c31481411f8637dc4c6514d8c52050497c8df7140d437693490dd146653844d250e784a21924302c14121cd0b4e175860505a5439e1fd90e6a1fb192412881f7047616bcacb872718fe06dc2e085190a425004a6950dd87f618a412886492349432e0a08ed08f931f2436191749e3b16bc2e84ab3807200dc284496b82fe0c220d5c1ab12d5156e1ea86bb0b3618e424484510a06156c90a9595285a0b24037813d156528f632c843a8dcf18a48bd422b8dce46e486e8a3d0cb608ac37391b90cf63c74a40845121fa358e6b192149e3b1b9c8dc90cb147a1aec11586e72372114478e94210c520f5490a8d630c764dbc1fb914d16a645ee193917b2995453624b91b89ac74bf49fe8f2b15670fd480f4a3d8d7608ac37391b908a23c742d186291ac62ca45908ab30cea0fec32486690fba1dbc2118421063e4534592863924d2142416195751479453607e862909ca4d9c9b08199049609c48a64d638d7608ac37391b908a218a493482c31ac6357c90a83d516ae2aec93c83fb24db192498451b9a3722c8a92ac7e50e8a424290acfdb1fb250ec1bb926ca3c305a40ba8f4f1c8e02be06780aea1d3080c33d924d0d3a5602115c6bb0b461b9c78e822b0c7243a48dc90cb08a2140c2ad51b996a22d8c4db823b23721f043e587830e8a1d3476851b98b163b3459a422ba1d245cc86591731e3a0f54228822b22eb05fc268422b8f2e125c115517396c62d7cad089b68ab70f542c587590f2a1f0c26883010ba217542ad852126e1453651e863b0525445e0b9958aa1fb0f5486545038c521dc43c6866f0cd214842fe91750a0543a659190dd892e2c82865c49716ad42fe3248668a15f2d8c55b94db16bd3cae9fe92149e3b3c74244848316a13c76591847d16411b9e35d820329ba50842d1867b24d2523434a948b0586183c34e82e70b06050cabd86e6954708ec2d790dc8dcf1b9c10d821d25a207a406881170492036cad346e78142054c0aa80af0e2a50bcad3428198aa2bc4051d4db18b10266051828115a61b9c05186af01322f6c78e8b8305da18bc2c8848f0d061fac85187f30ce228ac0fb8a571546308278ec0a30dce1abc140897712f6499a373c28101461b9c569c3e324c927de43883130d0d1b9e1408ad301321b9c05186af21a616644fb4aa38b76214a4fbc2ed0ce23c743f987f10fd61e34851939313ee2e9c5f681f70b2216ec1bf8aa29e3b0bb43179085265647244648ba717960fe432393930aa61f94125824f0e8a297418182352acd2b4e05186af0dce0b3417e813f01320bb4807828101321b9c176867d01461abc24788c71192275c7f688710e5e454c8518ad30f1a1fdc39e939323920c0c5d38bcb046a41ec33094812a5215d452e92cd049e148438f4efb8fe21dc421049e18f8e1fc2373c2810146026437395290bae0f8c2f085e707961abc317838913c2228c4538b41091e16441bf92cd0d062dcc3f983270eb60e8a3e3c78d27251b9e14092650502028c35780990c5e1b9c4f090850fe21fdc3c6874527260c0c182823502f21f1ca5785210cde111c26e47c78aee15d483d8b4f02961f1a4f0cb2f118e232493346e78502028c357809905e21b9c526885b10ba499a373c28101461abc04c94ef249a2cbc24789e08503028c3578efb18f61b9c1f1809905023c745458a05049e165c176867103ee53aca1c93230a9e1544398872f046a216438592990c8219148e18c709e3b1b9c05186af1df60f8c04c828105da3cac3f58f1d1409423e332841709f13cae491892523924ee46344f1d85da428c7f6813f19653bee04c8829050138fe08a840701f532ce0528dd719651b9e04c828105da028c357862f1ab21a1c3f590a31c7e1b9c545943914091b9e04c80a30d5e38fc5da8c7b050235642c8862f05da1a1c3f590a30fe21dc43f987a3140a07dc16a86030496094c12a826b0b321c4c3738c689c7f0264317828105da028c3578d59103125d627392ae8e2706cc38992bb2545258e3b8862f0ce213940868327230a198c21049158fee1d143f8878d060638fc333418785da061a140c099122a028c357828116ba3bec491892507c6258c1018975014a48fc87583b527fa0e2c953915a9df70bc4545896392c6482a4bac203014a48fc87583b50716456c7ee81a9286a55da48ac91512e930c629c928e92eb028c35789cc922b0a0404c80a30d5e245413089751df60f8c2cb862f090a1a1c61892089df70bc4701c4ad14dd30c63f587810fe21dc41fd84850c5e)) (q (ReplayFast.packedGroup 6 0xb12237c371066d0b165df8c850706050476887870f461d6c8fb81f5141a163c2728675163216ec601425787f618a45b38b23111a2d7c4d28591064e1fcc3f887a30eb61dc44b1810d254a529c74f8425031a039412b853321ed08de8c5862908de08dc1628b0510322ada162c3fb0c5218140a082c48c0b18a45b38b230f06264c343423796d618145b38b230f060c0411b46058c920fec314818704a218145df47838c522d9c59185910d061fcc3f887f70f461d6c3c6874529a614849478b5f064e4a941848e9f033208d4049821488df462c314825b241249348749525027e051c34d846f0f561f743c194d30a422b246428937141a30eca7d94a3191626441a383949593482409f8ac90fd61e047688a3911620df4a514ac98d0649442c88bb68f8b1aac8c5867b0c521f14484890d18ba2ea42c886830fe21e3485f8af10cb61d8c6838b5118aa0bb419390250f7e40623e2c3fb0d5619ec3148c8102f21f1432d87632902322477d82ed0d0e1fc43f587710f02428c21180fd02ba04fc7f68ed113951f161fd86290f8a2aec6c38f1d1bee2c1456486870fe21fac3b8878108463b4407e813f02b93c765b38ab70d0e486485f4c8187f61aac33d86291902196c3b1948119123bec176902524e63d9277dc3fb190a2efc19384210eda35ce3c090ca99132c8c5af89a5064e3bea640c3fb0d561f1455d90251eca04ec233807124463f7255dcabb16d72c141768ab6957718a485f87dd0ede1b04210831f24de26941768df709ca32124d2cb6724a22d7a3e2c62904b64824874813f08de1f7485f8783960a2b2457f8d731da111be1fd87830d823b44237926b177d1ca60bf8f62858b19dc32482510e5249d2115c0990d7608ac16293cf0e3b2aec228871d0cb6168415c8629014a1d8c3e28b6b05d62694640847d13fd32068128c7f9e563f725b5c45116da2d5c23e8c7f0a4214947db8b7495771c7431485a105722a44052876316c628244d2d3f52b0e1b8238ec5a105720b0c38e84510f8a2aec4d2867705d6093c22886291fba357c23e8af7217e0b4c3ee84152abd2aee2d082b922c126963148b6d15762d5c272867507f60b4a3e2ca85092629a238ec62918b22a446408b010cea0fec2728649049a0b4c86e844b0fb630dca6984e90cb2148464485c10a3206dca5f42c58d764f3c162441381f252ac0a742d3934a42fa162c6bb0b420ae416984130f8a0b1424b8a8129c227ea162c6bb05a6104c3e284510b420ae42958497058a0bac127871d18fd0b162d082b90b0e139433b8f1d058a262a3e2c4510f8a2dac23e876316a52dae2d082b918fe149c2d082b918fe148432d85a1057202943b18b6b1f6f17044c88519278a0a546a9d19507751f1622885a1057218a429585870cde31fc3f1847d0f261f2c3b189b488270b4c35d85a105721f1462a8a7f0a56354c20947c585a61aec2d082b90e321f1454694e1140d1f1635d82d30e32168415c852b0f8a354e175824f0e3a354a63fcc7f27fa3caca80906e9aa73f74a8190288f8b19d42d082b90f892a8e2568a628f8b161c29584e5131a3f0c162c1f7047616bc3e08d57058a0c7c1be80a507751c66209876316bd104e314852b0e321f8c33785a105721f142094277883609da3e2c52b047616bc6ab84170f8a400c7db956f2986160491f47c5a7fa5404ab08fce8e33161c3c987cb08271d8c4db42d38d76168415c82c315460b4c228849708262bcc518852b05d6093c38e8c7e8827168415c8629217e1f7438c841315020bac3e2931d014a08d40cc8214882718a485f87e30f4614ac6a99365082631fe8458ffc85a70b0c8ba825105a60fec62a8a7f0a560bac63f5175858628cc57f82eb049e14ac63fc71d1fb90b4e3148d5305a62a32551c6bb0c5231fc22884970b420ae45518af3134614ac2c3866f27121f2a551d0bf0fc61f943c987451e3a2a8c4fd823b12d52a8e3248aa326ce2f4c4da4f1d9502262c2958f1ca117400ca62837b243531fe2d082b90822315453f8af1154627e2208c5a1057218a433a83fb08221a543038c7f21162adc8b0d12f040655ba845d4d30fc61f6c3c98fc32116437263fc5210a56149c3318aff140e2a3463f824d047616bc2e08519036e52fc2b0872688231a543038410934b43743ed4411882219bc3f187db0f263f0c84590dd15fe3c744d250dd8c924dd2845c4e50aa21f2c5034fc3931a2a3478ec5870f951046290852b0a4e2bfc5468c7f0c9242fc2e087db0a321c84ad2422b813210441158bbb092e2eba6fbc67704a249b2115c6bb291a08ac35d8503092e2eac2c3852b08a218a485c87c30f9627226b1c23512d52a9612c8105057e0a3a4c8c5c10a2d1f2e11d956a8f93066407e82928a072ea41fd85030f92166c31c867b1396422ca708a548f932edc4e585870a56139433b81f7047616bc2e787c1058a0e1c5c5450395920b4c9348a548823026420885028f7f0dcc19b450384561efc24b848908a21aec33d89ff0f92196c3e584f30c72166c28189908f9727fc631817f28420c9c2c7865b0912114431486e1150a18ec12c936f07ee10843b987a3021a4a942908525033231ac14686fb0b820a8c28c46e185d61b84a1c47c993fe18a457b90bf0fba1cb4a1c926915091efe11586bb18b21e5e3df844b186e1e5c0a094210b46) (q (ReplayFast.packedGroup 6 0x1f14434c14b250d1c7620a8411033e1c723e2cb45166a1f345b0474d8a4e08ec882471d925a24bc383d26716c511be32c86a4886701ac94f441588221054166838d033e0a24a93923f06e20bdc1f995951fd10a26208838d033e16940529527247e00e41b8915d26720fcc0b1912d042a015c081857b05124d64204936e882b067c95e86ba88231a5c0cf822b082a10cc383846f0e9a0fec33a82c30c521c746ba8411152a283458295970c92093486e94bf19161f6c0db85c129a6195c9414411833e1a3c2084749952a3fd4582446f85861a5c1158d7508de0b0c6ba87490f891f865228ff5156d1f163388af114fe1c66324824d266e0bc442c87f088df19c45488b0105e221a43f8846e8e0f1a5c0cf822b082a10cc383871d0e321d8c5b34719833e1a3c38c474d98ba168477d471d8d2e067c1158c8f0d1e1c72383c69704561c1c55194df16311c1e62c8b63090a194617a9042886710540cf8629257a19443838b67191e2c1450695970866322a383c7070ca210543e287498c52162424286830fee1d143f587810fe61c2c58c823b0b5e1d343a447c593f22bc45a8953f241e3152383c4150d2e067c1158c5916c6121412d8a0917fe55040558e7c8ca34af420a8697033e08aca7f8b5116ce067c5b189b70b5e08ec3148485220a149c9228b60882b194420a8697033e08ac883866b952a323ca708a0c8ca310540cf82ed08de07ee0fd87ea88df18a4343932b090a162462c4415a57a1054176819f0c52207c1768c5917de11bc4fc87f3047607dca6a419f833e16fc55d87c50cf6509c49a893716ce052c89d91492111067e3f085bf033e445422e87c50c5239ec1fc844b0ca20b0c80046518b7e445473d865b284e19421f0c3e1066519463238677152a2834601824f17a607dca1c85bb01561c1c3ee872f046619ac32881b70a4246ac6454e7ba84e30ea3f0cabb0b7e067c88a845d0f8a165c15c8c3b089616fc2cb82b9126e24d41c68a0d180602ac3f092071cf53f0e30391369f6f509c5b34efb98ba452c5a84abb8f8a2aec25694271805361e7f682d713192aeea138c5c911b4bfc78447c58b7e067c446911508ba19ec3e28d8715760b0c6bb90012112112c47888f3168a052c89d4abb8b7e445433d92c31575361e3e2888d0b7e067c88a867b241a2aee22e8b45136e2cd422580ab1b8239ec92790888f8b22341c6907b08ba0bb40cf85970b7e1f1455d8c818896409a55dc2ed11e627b45f080ab0fc2481c72f49098cb61a8a45bc6810c522d142258abb1e392236338819f0c52242422e8c81111a0b0c6ba9001089630945398ae5090a22da446c19f121232042cb85bf0d421a9c303861505ee548444684ad09522f82683ce5f02ee3bca640c65b226d24262df819f2229223648682c488df242448691c927723152189c3f90c8e4e4c5e987dc833f1aac314888d06262a54237838d20f630ec1fc864727261f745e9819f16cd2f4e396867705d6093c4c9ca570f9d11be18986ab082b11bc62e43138b7e0c4c1c6907b082a264c0a5929c882b0c4c1c6907b0ce222342cb85bf0cf60bb43e2841523924cac2ab85512a4e48fc91885e117a6093c16a872f10b23204320851699031e3442c93930c8a30d25e9c84b22be2a3220ac313111a0e3483d87f10fd61e3485184150e3f4ad49c989ec882b29cc2598a62862722342cb85bf0c520c4c20a82c30e3e2f4c1788a7f148a212442584850406029492890eb1a5a2a340d4915b21852f4e343848513f22d448978bef0fde2cae0558e468e3f223438f82f115451c7e314888d062610543f8871b0e3e1fdc3a284ad29ae2cd238fca7f15e22d441788bd32639105620a84ad0e3d25d6178876314891c7e3b18b34882b1d8c5a84313862622342df865b05da19c431481fb0fd64cac34385570a9e121453f89f917de093c3dd93f501561cc439784150e161c7c4ba82330a42390462b41fba14607ec53f92b513f1061e1fd8485030d0c4e176862906261a1c242887115e10c4e3f5831303f62bc258cc9f9095a2772551caa314fd26569c98b448f571eac5a8488d846e0e3483d819f163226544c9888d05ee0bb48074b19846e0e3483d86ab159330ec2598c02932b08dc0cf838d20f6264c44682f705da11744388ae5089640324c9cb4509662cd2446c2ed0cb608dc1c6907b0b2e19ec3e2888d276204fc7f6872f22a61e343fb91c9272624564798d07186522364f684b313b920660a582f5250d1f1603280390066017ca1592e68f071e3431486688c0b149464542378b3216fc3558629046e18144fc8909121a31749dc82c518aa2d442c694fd03ee0bb43428af10fe61fc43f5865b0e161e3485182d50bfe199c290852518ae46ac0db8bef0b762652302c6ab0c5218143c18b2b08dd1e0e3c187ab895a2cd23c1c5990b7e1d8ca9282c5095a234a302c48508df12b460142c584b6080ca5190eb034e456a11bc5990b7e1aac33d862923161f1422582371212243462e8ba9184a164432c86830fe61e8c12b8af10ec6341c5a88c5505da0c9c08690190cc611bc48a42578c522ea42c886830fe21e343f9875b0f461964a698521251e315419384e918ae26445f7946306fe40648fb82ed04062d4211bc7c508aa112c22986ab2316166413585bf0cf618a411b82970cb61d8ca4082571656) (ReplayFast.packedGroup 6 0x65c0134975880611e2496c14b05ce242e2c08478920f190c49c47d1806e00d414947498b6e0dfc992471388ba32045a246ef84a23faa371d369291a2a32348c6590d51140e2df86ba870b11bc35d85bf0a890e06506865b0cfa100c83d92a918060e4c642957b015602d41938e5a85e711746408c3c85030a6c084843e846f24b405141fb8c2a1aa2051c2f303f6028c11b828118be095c3078a9709060fec0cf8629291a1f2464383270b1e482409f8ed126fa1e141398bc8850308dc05182f303f618a44ba94ff0d1e0b0c6ba8d7905020fec1c184830406168c972813f1da21e1c3c287a30eb647dc8a642818586067c62a82810b460c9c2df87971fe108de11b80a30c76095e3898690846f028c31d8aa281470bcc0cf918b014608dc35a8c97152e0bc48154237833e462c0fd8629046e19d41fd876305863f746b790290406192412b9163152a1d24126878526c2445c768425787f619d43f887eb230a1e0412592cb1da108de62e8a7f05e21d8c1618fdc8147067c8c582f303f618a405182370dc6325a11bc19f23160e0412b823704564014aca94b3216e3f441808f82846f07ec12d819f231608dc8029595216e3e0c1808fd12af201bc082813d254645d212bc19f2316095c815438183f653fc12bc2370455028e0fd819f23160bcc3148c5f18ba164434187f10f1a1d8c57894d3272614846128257251e16640518c5485e7067c5d484ad1715094e3ad87a309ca163c17991f683f7094c5a884af03f509569e591d12995094e0fd8503095e156453f863b0d22190c34b86290d72094c578825113f216e487d87ff0e4a1e3414c94d3272606dc2908c2503763d0c62b42538ab229fc31d86970d7216544858907121a439c33c86430ce618a412c9421110e3154272858f13f207dc2dc90fb10021ffc98785250a66315c3d187a10cbe4a941c283810c421f4412a82530d7a1bbc0ce50e7833e156452a863b0d22067c2ac8a550c761a5c389c6b90b2a1a52281c1fb0c52190c28184af0e252c1e2c891cc8e2731741768591246e16dc5f74503833e12bc5d441fb83f6140c5b4819f17821c4c3478c87064e168c346863b152e0bac8d2471398be067c5e086290e26439c583471398be067c5e08713152e0bac90a47c9978252347ee8c8727fa0c9c19b90188e271ae42ca8c5f033e2f04314863b04b205041fd84831da21e143b88713190e0c9c2c7937d0f9210925ddca55177653844e5450383f625d40cf868f22f6181c2818b2327a645ca281c63b0a05453657f8ff515191e5e9bb833706e217a2281c9750d1e46e490789750d1e067c281914d0f2d48560a08ed10e6a361a281c19f0a062eea907c5950d2546e60cf8ba914fe31541758327234b3f8480d91a1a7fa0cda8bdc1fb15471a444bac6ab045507ee0cf918b03f62da435a8c9705da40aa0fdc19f23162a8c0fd82c31fba259e38c8a4505e22d9a0fdc1fb0e3225d45b341fb8f56067c8c581fb177e31744b38a0c83f718a40fd8686a2771644a754aa3833e462c551917b045644ea8bdc19f231608dc89dc2f720852a8e8d0822b234219ec32d819f227652048c59043200a0afc15282a31e163eb48bd90b722ae01ac0678fd12a0239f483a8225154545ee7c1917b06023f448fe922ca34344ec2df865b033e08dc8d685992316371c80282a51e1646947c183011fa2468491651a5a16e03749f5517b9e6a05947c15175866e458675f90710836414a89dc19f231640ac11b86baa1d30bec7f3471f871a1c7a845c60d08e541be17f948aa05328cc1788b0485c7052c1714fcf8b6e43ea73dd4c929f1360e1fc888c830f18a40c34d6d849e0bac33b864708960fe43148c59a7261f746c187ce911b22344c9c6770e5a264a551ca090a56281a49cc5b921f524be3f5907d27950c4e32f91aa833f24e40cf8fcf154612d46b6419f9f9e3164551819f062630f44978e7a8627067c1894fcfa57a316277dc14b2411316662c893995462c040cf893b1272499c61e8e7b8952317a6b6ca730ab22d12189c629187a2da41898a9698b3067c35a8aa308ba0bf481f844b18762d145e9c2ed20252c0625a93dc95771b043434aa3a9e22a8a2acc6430ce61562513c72f0ffe4e422acc24f05d6289c42c85610ab1289e175872f0e82289a551c19f116f22dc496c4b7095e2fba45bcc5f095a301238ed4cf0f751c6617682eb15291c1e53f8a970956298a335ce5f02de3d9a208c60d08890ba621f843d080a0d2a144c1751cbd067e335819f05120ba438e87070e32117416184110c5222dc1fc844b1ada35ac496892f8296426a496ca4505a62ada335c28905d21c74383845d0cd619dc161862907f2112c32393931ad61f746fb87cf049e28ca38cc45d05861aec6bc8d752002112c5398ae50e3230ea45bcb4511e223cc93342e988220e341448707033e0ba438fc5a108e6183434a466b94e653844f642e98d7641ec335871f02960ba238fca4516ce537c4db466b8cd60bb42c4932b0fe61fc43f587f70e161e3485187450e3e26744c64707833e1c7461b8707111b1f749c947c586722642383c19f082224bc4968707033e1c7461b864707f20a24548862917a51c76a788410882b2d9c5a283f9116d0a260cf92bd0d76104420a82890e3a53c43e2920d08ba2d1455b844b021e223480047c5a2b2)))) (q (q (ReplayFast.packedGroup 6 0x18a45b382f10a062ea43f8844726e5094e0dc82f3148a067c5918629136e0c2c5b486730c8616e487d88010ffe1ff43d1878d0d8219a42818b670b461814a468b5f166a1394969837f04da094c20787ce8c0b18a40cf8b2316d226dc32185b921f61ff4360850316ce06e4a468b5f05fa0c9c7ea91a120110c2e17989b70cc2067c591830b27a62d8c2d7823b26d20e16a468b5e861708dc17981b9148a067c591840316ce0e14178848f0615140e247916285e706e417982c30cee181428182f91fd2359435a8fd505d62a5c4c6864303ee16e4a4690fb151a298c400858f10a51b8e17d8fe88c0b0bcc0dc819f0c52196430293d317761b8c1758a3315222634a6d858b291a43f2371c2f303720b0c17b8fd48c0b3094179c67703720bcc28186050e320bac54b8643291a2a3453184e50b1e16dc1bf898d21f607dc843460585e6140c330823703721814a1086e30ab2283ca1c872f0e3646fc0cc82370c524fd49918235049e3fac64885a30372067ca4687c9295a2a8ca77841f20111b8e201867d131a2a5c0fb85b90c8643ec3fe872d05aa092c3108a630c721d242c78a8c8d8b098ca1b460585e6140c0dc86290c0a156464b913b141d18164c68a95160e2a5a281c1b9033e2f042ac8a5485e719840dc819f05e61c6417593d314aa263420aca910b5e08ec37142f3846e19840dc819f05e64f4c5dd948d20f6434c09f8d870e621cbc85187a30e361cf420a8a8d29962a4220ad1bf0606066411a933485e708dc17986bb0acd0bce0cf823703720bcc33085030806105431f8605061731fc330830a8c0b08dc3308503080619f4302907b0af2515a20ac5990b7e18a40cf823703720bcc33b867d09d610542238f2b0c0a1b141278d5f0e2650e439787710e361e3442c91bf0cde17f40cc85210f221082389ca0d0b22478491746c58cee263454a81f722c616443f590a31b0e295c09f897506fa4a145314605846e123c8698a0d1806481c5954415833e08dc0dc86610a06100c185ca3d087e518c15290d91d2d0bce52a89cb0f764c8c39782350e3646fc0cc933520f506e69348237241a0bcc18581b90d6a0bec7f49595216e3dc41808fc12af204bc0b68efc85e706e418582f3082a0bb461d83f908960bb40dc8b6b046e067c3148df709ca54a4ae28c84861706e418586b505f6404a185c1b905e6067c17b888a85e730940dcd269046e48340dc86b5046e19f40cf862905e624d4185845d0d8a2bc43fd83271876325c225950720a2323c9bb85990f2e41cc2de86048d8b0964a40920324de4a3c2cf95c50c7a2acc32f82bd057e0cac2a5801900e6091cab3430b833e0bcc49a82370cfa198420192a915e20c9c21481b90d6a53bc8199463066a4ddc19b9037003e0c2c822806b06a60dcc1b880430a661494058903f20760d047358455017e1d3c1e088d10d7d0bce0dc86b5046e19f40cf86290d8a11741798713204e190c225901318762e6c478848f0d0e1644a999121246e1fcc3f887eb186a15742d587a32146197c16c8c37122a04fc50346c5837208dc33e84030cc24aa4314819f0d8a198411b84030d6a404c3bc83272036518c19b837308820a947f04779990e12dc5fe46c597822edc5df8b230b1a47344e541b9a4d206e411b867d033e196ca4088190f06292422e86291b1a364481387790e26112c4f081f718762f8424791630b221b123c1c237103206e433e819f0cb652043c18a4995921fee0cf89350c520bb42478b4507f2112c64447838d76196c2818237103206e433e819f290218a43bc89e11592123c8b187830fe22d145af877107f21fea3c1c1f7037208dc33e819f0cb65204314848f22c61fcc3f887eb0fee1e8c85187451fda0b5409f85ff140e30cc2258782940f1e34314810d09d24e4c18283030a4230d49818f2093c318a44d2c9ed141a1f1624789e122c51de60cf8b231736272c5db8bbf07f2112c32391c90fe21fac3bc878d214650cc7f685210a4a523c3e28bb8926b2c8c1768bbe911711743148d7b1afe40342258c3b17362d144f68be1091e458c2c881f70d8b0dfc2dd9118837308dc0dc8567a22a0e062ba907a837308dc93483851032100c33e819f0cb6520412c86bb0d3a16645c583811492434c0a48145126a1b142c08391282606e42b3888f140d1b16524819f046e2e2c2cc867d0c52159c447888b16be269488487f30fe2160c3d1878d04020434274852116c2558c4c845678cee07dc1768c851806163c19384e50b3218a41bf85bb04a61b1c2b387e30f3a1d5c36284e9021a0e8c64585210796470a578cb5f05da3212551d377066e0dc42f64a07954654ba49ac4030cb60964247907b2a5224d449b8581140e06e4551c1a715e129264db82ed14190e060cf82370cfa196ca40881924d22e2c31483808373100c32d8259037210fc551804b022a2922503c58107220e4ca098026870341ec86983812af604fc247916320321fac19390a316be3fb45034b8b9646272c5db8bbf09ca07dc33b82ed239216343f987eb21460b6409f897506fa12e45c54c818cb2188262bc2f708dd315625b8b8a984b19645e4c2f70a0506ae55981aa882b067c5918b67091e10525d4c19f0c522c8c5b3848f1e39140e35285030d512bc62c0952b032e0ab4222836d23c92a8e201865b037210fc0258115055a) (q (ReplayFast.packedGroup 6 0x43c31480090c92094433b83fb030e329c2729361297e37dc3ee81b70896534c2748c530a423d0c65841878c524a3c29085391c46534a087c6290c92094414b8a5f030e043c0cf86bb1e3a39ec3ed82ed0cee0b3405692451952315c27392df1895043e31480090132043c50389938c9209446bd872d132649d41fb8c8494ef07dc16a4a07821e028c0048099030e297c31489f71aca31d2087c297059a094452f81870012026417582ed140e49143248c571e421f6c390829b053206dc087890314f62404728952e940f0bb40048099030e297c53b8a071acb18a49228c6f2b2e280a503c2ed04a2281c0048099030e297c92284ad1829281e3148a0694ef0bb452f8871a6d631d20c3ca5f0012061c438819f1cf60bb465b8a7718452d9e2c58ecc90e3061c52f86b30c520024324825110e232dc6118a771b0635ec5b38c5294ef0bac558898312fe54a4a978201034e43ac5ee95c521da329a0c3ca5f0d6600240c3887118f9061e52f8009030e3b8a52fc8331aca067c78e87dd08a218a432482510cee0a5c52f842907f211743e78d6b24d20b0a52fcd65033e39ec0048f1d20120bac7db82510c921f6c3908299036e0a6c0848297291a114438f83eb2052117493482c314ee297c1e88ff6a05354a42018659070210fc222869d06da0d2c233921b0a3140261158fb69fd716b41e891ec9f6f1ae44194f9d887a0dac17440a38012125c23480a301320fec314864904a2264c6bdc73f0fba0c1485f81791af521c6176887120553c86314939329a6312c2938c469cf7495478e4d838c52360a6b2c00918b30264419c5a30d25141609f8504801330ec419899710661924004855924d23162419c8330012192461990fa9877128c0cf4b2ba33e1a0a4cbc5950d621a4a207c40316561a52004c00924d200242d1840f0c461a5213ac2eb04e9103e3ff82510c921e3485f829705861a5c33b82cd132e0bec6b2840f2309265e16690e880130024419c2ed187506ae2908f42801312bc3ff878d001206ac9c98c2e835700243ff878d0e4a19241288299035606dc7289393053f240c480952e83571e3434b82cd052e0b0c17c8fd505d64e4c53d40098ffe1e34392864904a2002414c81b70c521564a698a890a424a3c63394f309d239ec63a400984a219243ff8725053e1ff43968677080653c4869907b0e2654a409f81450ada2784419883713aa0b5c00489970356285a78ec4510c5242fa74bc17f1fd23dc4aca90b69cf73d0c6374e5b879617b2720c52121251e463ee87db0d8241f43c8429f808200fc14f48538b22214a6c8c4e50b1e35fa6c6c31f09f9361e2ba83ba9aff19dc2dc81f70f412a46548872e9af7111c26f442784e6109a39dc62b29a51be639d86f89adb189c9ce4d5f8f1a289a648c3d107aa2e32644c4630b2e0f8c1bd83732afa4eb2643c5a3256130ee324862518752d9e3968b6721a5321609f847498ff11440cf4c59a79643ec2db8a68986716e46194c3b84a239ea1ffc1fd027a137a1fec56d0aea17aa0fec4df29761382004c4e50c5220043ff87fd0f464614396810d25a60ffc1fe82dd0a66062c0ce81fd001130ce2db89e6984b0a0c0b14be181d6559228dc5bd0a350d1629d865d0b7a0d1428b4bbb87c613824f0c5b929051416282815f07962782384c6650b9a111c3844bb9813e0e3c1dc4ba984064e7a5c5c65d087d2dae592848f16e12da62c981ab8c7a06aa35ec6bd21ed2d9e09f9274968b532491b4b2b8c0e10fa583d08b0d1929ce00a8a7295e316642f54ac985aa453c3444ab78c520c9c48a4415882a457a54bc5c10cae3902548c71b04e92a362c4868294e701640834a4989ca49fc9284a45807200cc1dd4a0fa5b21fc2503cf9d0fba554a4f0c093074d26960f594ad242126561b583ec926b16ac92949158a564e5c9b248f18c524812468c1e7039d143e293850e911b13b42a18dc891170f2ca9b4819849e190c3fdc5b903ee4c823f0c40325c50e061c086908f93181c15b47c79ebe05bc72c47338b760dfc36344b982821214840873322a61e243fb87c6870f0e1c25c47c78d12155451c47c58aee086a3ddc59904311e5e30f86c5072211e23c8d30d0d051e0e314877988aa19a238ed5292a5a11ca38cd07d21464e42389c149072611e2302c599043510562bb912c870b093ca6494f726a50c2e21f93ff08890bce2df915e84db0bbc38e42538d76456211bc15d02c6020c0a741b9977e300c1e78c8e833f067c1c48236833f094c0dc8b45033e2da42588b34833f06e41368b67033e2c8c12989950fc61e8c1798b6329960e12179c1b91f6e09b60cf81b91646094c3148503243226520dcc26d04a611740dc85591ada30f20dcc1b9152e29cc321898d0b7243ec3e387fe84db19dc129845d0c5209b417982eb049e509c18589ed07f2112c3238c58861750e4a70872f0f8e30da179c1b9033e29544c69427082909b612981b90c521c64136824f05e60c2ca1c89a4861718a439791530f1a1fdc9c9850318750bce0cf862917360fe4323888c84db06e40cf862914aa2a543e28a7284a70bcc1298ab70c9206e4161862904da2da433989b705f216e46b290fb0ffe1e343f090bf081e3f9a136c2f304a6067c591865904da4f4ca4690ae84db08dc32c81b905e629141298ab7049a19240cf8b230806) (ReplayFast.packedGroup 6 0x183411885c50f7a2522118c543143208ec2938fd3208a1fbc17a8231015639fa50ccbc52492318a328c5b509ce0eac31e86230c0e1d3450c8651129128661d5863d0c4607dc17686870fe615cc6318bf10ce2214c5d5894b814a16946184949a26e2db24a3cc07095a15cc630481f8756157431e860f103e2c2460380a301562c9c2b98c612a82121473e481f8c0e0eac2ae863d0c461a8489b8a9b0aea150c40f84850e9a24fe2568c088e9b16d43a6481f8c7a188c306881f16162b645798527015611e4434d2071cfd207eacb8941127e499c631455d8c7a15740cf88691432026431e8947134e0eac31194ff13720bb42b9881f13f515ce30686070ae61a824a3c63d13be209441180a31372499c25689fa90d318f425b89de8fab0bb487d870d26351d7624587911e39157631e84a113bd114e32285890a4e4e9a1d5c63d0c76328c1d5819f094230321d5c63d0c76328c30383ab194e02646068a170156491489b8c9b0a86327c293823b1cfe1fbc7e943ab8c7a18ec25b8c0c83bf18f430683ab10d2077c2ae854f0b6e2cdc176932b0fd6428c64282d8875712140ef863d0b6e2fc20efcb550c761acc0ef848f090a190c31e826b21f61ff439686c108a624445d583e3249a0eac659813f0fa9114e0ef864321f61ff4360872d0c7a18ec306886908a632143ea445396d60a1e44988910eb9077e31d863d249a2dc40518b0f0c7618f46b68c9f129a251c4a4894b0c8612ec31190fb10021ffc385878d1d1635d474982bf050e0af433386692312077c229845508323ac406584b722dd3a4e31d863d0c1e181c15981b7142e07dc11980ab181935d631d863d0c1e181c6ba8623050e19a42238e929d17190c87d88030e8a1ffc3c688010e1618ec31e8947129609ac311860d0c16182430382350bce41cc143944b0cce19a4184836708aa10647588e8b142e43cc06482cea0e708d432190fb10021c2c31d863d0c1e181c6bac2b3036e43cc50b4b778b0e14ac5bb49e98b5a16bc4f44d6d96aa18ec5bcc5c50d652dde2e78d570f86105c3c68d6c96c31fcc3c9856296ab1a5c04c4b478a4e148c6514b398d5a20ca593c9bb16ee2c9c59c8b61160e2d5259cc4a116712c9e59c84b716f11d76932952727721d724ddc9bb168e12cc59c49bb93762c9ca788b559aea2d525bac36d069926ee28187f30f262ce425b84a116c226ec2598b4693772de40878b75137608ec5b350298b3245da7fac3e3076935e61bc945e9aeb12b459c47238c56199a38fc5950d191c5e83e8938884f0c9c82a42d38bda17c42ca86b4859f0754a044281821a0c9c1674279884e29bc31482970586028c3248d791fc235d438f824d05e22e144bf89830406499c63e83fb26c23fd416990dd0e461e14223844b0e2e314c1408bdd21d640140cc841904f10a06768813f2412185430f828094df026435a471f884e2ac442e885b0146293414b82c30e3e067c04c926715161dbe24290048e3f028c526885d10b6499c5378a8a884f0a5c16180a30e3e109c526885b10ba499c54584830ede3f5e24b819e8edf0264802442798b20a5c161871f033e3c743ee87e30f46028ca46876f091211441cb862920520c9c2138fd70f7e3f6a814cb73129e25449338d6f892e31a2213c327084e3a5a38fc297058640a438f8c59033d1c7e051871f165e231c4649267176a124c5cb471f9e3a1f7412686290146192414b85a10d2a183c6b7847d0e3d40de9318b409adf168434a860f1ade4d8438fc71f0abe2d72814c0a3149a297442d885d24ce40a4545819f14df124c53750298132441a804c4c31fb13c868cc94109777165c5dd4ecd87061e824d2c24513492236275888c9d7319f48444e978c664b4a281c62f0a050436319810c9cf7098ca95479f8d561e7a583c6ad160d06560ca94449c4719fc8884df78c4e4c3a6d5c62b24ad1bfe01786fe9b0714842928517196113a69b184e89af727d450f833b13cd2c1e6b5868d160e181c2ba86a09ad715a42b686a11acb184c2394c8986ee0fb24c8c657132130c61f183b9076a4d0c1c5946b27592eee1f185ee95670f8c5dd84db0302322254dc2f70d491586037856094bf149c2928a9a948f48ac1d44a07a3ca41ea14fc29f24a1166e2cd8ab28e430c9c3904415aa2a19f420a49f78a72141a4c9c4171d711c9e03383ec853f149414f4721879a5272371c48917b9158603383ee853f4864849429ba4a24e8ca7d4251a43e424a0c3c0a50429043e35793848147028c2b0867704a21924314810f030e1b8c0cf84971e3a1f7473d82eb05da1c9c22e87db0e420a640db829b08a20a7a2b0c6e308ba067c73d82ed05d611440c38629052e0b0c53d8d6b07f237da14fc72d0cee394414f83f90f9e13942b082dd093210c409f8dab2762518c9378c0c8e4f30bc54483f90e4e1f3a051c0a3021e0a5c2df8a470d211c9e27284e718ce30c463746e3821e028c004809922560b34a3b4187821e509c051c2cd052e028c0cf81870d6a0bec74b4187821e1654051819f1cf60bac00482b9094229ba051c0a3030e002404c86291325028e3718187014618a400489f718f91b8e0048099021e0b3414b85950d1a18ec16186e2830f0024087864904a20bac1768c59156225fc4c18599030e31f4a978e512496308c0db8235145a07dc2dd8726830f))) (q (ReplayFast.packedGroup 6 0x17443be813f1fda0b640fa8eb90b32160c35e89d28efb0bb48e487f70e8a05fc183823509161fcc3ad85bf269e25d42e386bd86fa15b42c6832711160e8c2908e5a8ba314bc11782ed03be4724245849d0fe61d6c3f5858d0c1a174409f909d17461c845f445d1a1463fb44f9452f8a5e2cf4226920d17ed14be22683ab0c1e128462d8efb16c9113625683ab092e30021d5c0e50c0e08f63579136845f18ec072822f19720eac357823d19250eae31d80e5045e3f0c65c430f90fe31e211ec4a1183d062e1fd832709061092072c0e507561f645fb40e58c1a49240c584a30fb2077c4a3858d0316188c0728429125a24fc5c987f30fe21fac19387a30f261dc483e84f90a5e14b424788e311be16ac87d85fd0842109409389e50efa063611e83d70ba103963ec8c190fb225245f481df128e140c3f987a31d2e00bc086852d0a5e1fac3f88771064e123c0c585ab0fb2163433984e50c46183432683f924be2924212844d0856063407284730eb60df43d083a307520c3c471807b0d7925260c584b51745251e0c5822f8c7608ba4a2c449189d24fe0ef863b183e239447091c924ce0bb459e492d98321f6625b818a875712bc0c5422f896e307a0c5c1df0c7618341d5818b0fb216341178c1924922fdc242881f24a21fcc3c989e50b5e450c9228c128fa72594905422f8fa624fc11787d316f624b40c547d3845e062c30687d3249212b45ac492d8c1a498a3e9c3ab031624b411d80ab03be18ec3068607103e12b4352924505ea25144a385230fa5251e9248c6c928b492457c422f831618341179249127f12b4639422f8fb2077c2d6893f015607dc176823b239244a4117493f831624b630684ad249228023ecc63b0fb12446306924890ff12b460f418b8c76062c3ecc3ab183e12b463c84a1192612cc04c8567189d1d6621986f981be0fba0c5c29d0315171e2508b928317062c1d585c7091e15cc5d845c78756171c0c581df0b1a1be45fb8bb1079e0c9ca4e87590efe0434291924518d91be62b983aa8b8f062c1d58c730ae60a7631d881e83170eac14e848503be49443f987a3095a09ac31184a9092e1f640c580991779062e3f887710fe61e8c24283fb0ce20c9c2e38e97021a1094210818b0a5e14b4093819d0df2115a3ecd2451726304c291810c875718ec65c87d917060eac63d891117b621fc2ae49118fb22e0c1d58c7b092e32544bd89770ac50eae3ec8b830c1a498c0ef8bdb064e18ec65c848f196a161c28187f30eb60eaa445c48f021a467c34447d98c7632e465a81df05da47243f987eb0fee1c2c8518745133a28aa1d5cf9b18410e1e33884e5090a0e1c3f99250850f1f642e641df850e1fac0ef863d1222222c58683ab0c1a32940918b6f142a0bb485181f71fda295c09f892d21023192496c671213a2f1c2c8873318150a1e0ef863d122232944458b0d07560a1c176812316dd244631e81df121f12dc605488b83be18f44458943128a302c256926718c9222e31e81df07562dbc17682870fd6428c8e28a14903f026435d42878c7a077c1d586230c1a140c3438bc7090a4924632423185da3fb48a7932a83bf0a1c61d81df0fd641f414386430c7a43ec2db893913bd077e1d582870a0608c431e860703be079c25b8b8c83cf4994a93873907be0f9401c93c50666006473480730a3e079c28b41df903e0a1c257863d13f60a1c34b81de903f0eac14385030c7a183c77d84af121e24445d585638b4a24b2143c231050e158c3a6c19f0a9b0264922436f86de07b42a645638ac618f43a686230c7a0eac1438231248a122c25d85c10c760bb435d86870fe21fac3fa87f70f1a428c361874505da1144245817f09a20c1c25083cb046a277c0fb82d50bfe3904a574563892e0a1c118863b0976491435d82cd0e0a158a143c63d050e183c17e8efb127d157676890df0a050a1e31e8287249a2dca143c63b14de2f4c1d54231928e207c2ae888b033e08c40efc2fd0c7a0eac32189390ffa1b0428184af03be0bb45a982871649077e1d586230d0e077c80949478756207c321855d12721ff436085030ffe1e34311888b033e18f438284af18c22eac488890f2aa6482c1018c63028654c240fc2310c7a0eac4a3855d0c7629bc306881f05fa410a40fc48f090a2f2c634909d05fa207c6074947846218f44a8894f24ce24fe63484ad181d24b673482c4911708c449f863d0c460eac2ae863b09761ad449684510916114c650888b16e61c146b7488b88a2122c32282ed26361fc43fa87f70f1a1b0c3a290930a4205fc268888b060d24fe2ae863d075608c449686230c8a114424587910cd124b63078c9d0c8616e424a87d518c23bec593481fa40e48e2118c231103e1a5c04c8fd6903f1a5c1188099033e11441d5848b0c761aec2df855d103e07dc176931b0fe21fac3fa87f70f1a428c361874505aa17fc849852102fe134418383cb046a52ba40fc697046202640cf863b0d76158c382819f0c7a1d362508b368e0b183c306892c8ca348642814563875618f45a9890f122216fc2cc812315e63c743ee86c10a060b145d542318c7a181c118819f226e02b42508c0884630eac2ae863d0c46181c4a38231090a1d3489b893e846318f41d5855d103e251c30686070ca2123c11882ed226e286429387050ac508c6303863d04d6) (q (ReplayFast.packedGroup 6 0x19142d4910b0cca173c2e681d508aa032c37f475f81ce077c43f83c103be21fc2c6875f01ce182407286230df62f4432287770f3a1f6c3f5893e853f1914245829e8eef0394304875f0df62f44322897d01ce1ddc46488c72a5e2e5c2d98511036e39424bec87f0ebe039c30481df1ab249443f987a3021a39745da487f8ebe039c30481df0c76183c5ee810d0f3a1e044be887f18fa3b44865813f05ce2e1243fc60d11be1d7c31d860901ca039c0ef8bdd021a1e8c3f1943318a6274c3dfc63d278a1efc43f49d381ca188c0ef80e70c1218ec3af8bdd12c6067c04c832705fa40ca4bec63b0c1203940ef80e70ebe2f7408687a30fc650cc629858112fa41ec63e497d8c7618247714963821a1e8c3f184510912424c2fe91b28ebf188c31d81df01ca182407389110ebe18f44afca6f1295256e17e82b48ebf067c3af8c7f033e16349a688eba1721fc23e9c59707c61b6e1c683b28783274c086438785da2cba19ccb85045e2d72073c0e503be14ac30480e706720e1c5eb83c11839039e304862304d6077c07283390fa60e1c47586fb090e16341fd83270a0615743f987f10f461d6c3b88963294e3a7c0c5842101ce031403c812702021b9436d809491d714cc292853104d62f444af895b064e0fec241858d0a0615743f987f10f461d6c3b88963294e3a7c0c5842101ce031409391ee8fa7077c07285250c121f4c60b833903be03942928609070e1f4c1e08bd08fa71f4c19c83870df618241e08bfa8fa71c1430385bd0a4220748d58339070e1bec30480e5078223ac5a080a312fa2b821c3c1df0672163407285250a42182431d8911181a30cc1c38c710b7a31940cf848b269a1fd436186b519090e1e61981df06720394292860918e616f460b8a21090a163411783870fd607dc3c087d3164d31ce0728521181a30cc19c848503be08bc3fa86c318e632162cb93ad0bd2067c63f83cb09a131ce304863b14dd319604c93ac9867077c072852b0c1230ca631c5d11877486478e4c0d981a03940bf819e981b077c072852b0c123034619c911186331dc2568c1c981b3034290863d0c0e16f41f18517278a4962606c91103be0394292860918e212b460b49cf970a028c58d475f98fa124c61143398c1218ec611833901ca0e96250819e867318ec0ef80e50c121494658852b196e16f404c8521181a182431d80e503be14ac65b83e317ba308c1bf83270b1e0f2c30385210a4a32c48d585bd12fe260c2cc85eb03c6462419c83a5012606040828162867318ec3048a2d0b760dfc30380e503be273c19c87570ebe02ac1e44c0d8b3229bc2f449cf8a4a14ac65b8cb10b7a360a1e0c63d03be163424792510fe61d6c4e78397064e182431d8a6f20a64f1419a833720c6007c03583c1016239f25bdc4a117f51bee304874d0df62cbc31d8bdd14de0bb417e90128e9b18240728b7b0e992f4e17682d896f703945bd81df0b1a1bec306849709422e242508b1d138a32141184b7b8c12039431d854d033e12845ca46fb8c1218ec30386fb17ba17043bc863b01ca1bec382819f092e2eca37dc6090c76183430386fb1232170438287792315246646f8d588df7482c37d860912321bec3048e5c9233052c5da46fb8df6170430480e50c0e3f5c3bcc0990d411bee07281df0df60bd490689c9158e54fc5d792510fe21e3478e9393033e043c5cc460981ca18240ef858d094612dc321862316f60df448c8327091e140c4ef87f30fe21fac3d1875b0f1a41f40868e9707520e8c49c85310a6600bc40a80c50ef245ba48cc91916f60df4072860903be16343069249096e190c27289c5127220046bf8bcb8e0a2c725bdd08b123118265bd81df0c12163c48c860d01ca12dc32184e50c762cfc61989e721f620046bf837d08e5182648c860d249212dc3044b7b8e0a24624b2c96522392466257863b123212dc5fc4919923216e425b89da92330394251819f096e188c0ef95070b1a190c87d923710021ff417687a30d82140c48c88cf119a158c5c44b6d895e276a5b5cad700122cca57cc44b14af0c9c281923524bd2866292939493f74baca6949dfa996274e8cf850293572cfc0048ade933b145415b4965a3a223c24a4c7a30219251e0529195247d24fe8479250925b245c48d856292332c848fa8b5692172ca4a788b4891c716dc2dc89b091bf052c4858a2290ff1834303843a8c1318ec5ca44fb8b32482c304860b0b7a52ac0ef86230c0e543c92581992ac6490427d4831846a2eea3ecc78d1e391df61768b268ba316349a6422f890a4942072c22f095e0394226822e81cb08bc0728705075712dc59e422f81ca0eac4bb897b170608bc9338c7a845f0eac2568c2081cb0eac0ef822f0b1a188c17680e50a5e246463d452f895e113625b8bf681cb08bc17683ab03be163407286230c1a181c2268a2b29f2447ca9c89ab143a04fc84e89d3111614848d581c7105e20c4a97444d845e077c17691c90fd6428c1d5858d0ce21394311860d03ee47347f6813f213a2f6c3998c208757077c11783ab0a5e174417691c90fd6282c851852f075617440ef822f089a316c176858d0ce2139430681f71fda04fc84e8bbd0e6630022e8c44d0ba21af62508bf68ba314bc11782ed03be47243fb874502fe0c1c11a848b0fd6428c3f9875b01ca16fc311860b0c12) (ReplayFast.packedGroup 6 0x1abc0cf8497241a2b8a119c1df050a039430384e501ce06740f3858d08aa13440cf85d10fd6428c3f8878d0fe61c2c25c8ab503ee0a7c574867105da0b542ff90930a4246ac0db8ad50b761e841e2823289a30bdc1834455833a039422a857309a22baa22ac4550ae7077c072828513be079c2d7852b033a188c306953f04762b14882848524922b8a22ac60d11be109e5f38387895a30aa142c6090c76109c40f84270c7603940ce838701ce1abc0cf8c7f08ba11540bf950f04061664905821b050a054c7ab44558c76067457780e5084e039c357819f1e3a1f943a28d62884f18ec07380e5033a079c303862303be4c2c19c913718950ce62c3852b0671079e0738607084e44dc21381e708a913460518b4888ab039c07281df0c76183451289e3248a286c29283c1095a274492489fe884f182404c8427033a115407381df01ca067c2e887f30eb6122c14f858d0c1a13444d4899f0e4249243a644d183be039425ccc63033d1156072819f0942125c4ed442783ce067407380e50c7626b44fa8a250146043c4e0819f0e0a125c5014387870e2bba129cb1501462df20f3c1e70c76094c95b8a02870f028c5a642538c76079c0ce80e503be18344d694db249227520f3c5c501ce182431d881f0ae6188c07281df0a56039c4ef82530c120e1c21385ad0b0e06743038779134619249b3938b0332079a213c60d08a90e1e31d85c50c12207c07280e7015a067a129c1df045e1fc43c680e50a56188ca699573033b039c30480e503be18f4129819f070e0bd4213819d013212e426885c50a56173425685b28b9b182404c857301cd16ce4da82ed248a150c81644d189720394129819f033a039c30384ad047a182404c80e70ae627fa25cc19d095a12e4072842704a6067c3048099033a077c073838705ea18f430384d1021e1de492285690aea150c2d98c6b015614941e08e7f175e446c5dc80b48b67043c2c68975027e08c448589bb0a4a0f02268c4b901ca109c129819f0c1202640ce80e7070e0bd40ef85730b7619c42728b43185607dc17685bf015647243f9870b10a64bcc4188b98897306742dd80e5084e077c2c686230a561f2c11d87c3220a355c3c694e4859f0104167419d81ca094c0cf838701ce0bd4213819d0c12188c04c89d9166207dc17684b90ae62f7a0cec0e70c12188c3068607021e1de42ba819d13c62cec0fb82ed097211cc5fa419d8c0e182407387790b4e026492280e503be163413586230c1a14ac4ef819d08aa1f2c11d87c1220a1b045bb91c90c8a1df222ac9db249227120cec52b07f6121411791050fe61fc411d87a30f261dc43c6881508aa0672213c42701ce0e1c17a80e504a6067c304863b0c0e02642d984ad09a2490c62344d18c12026407380e503be18ec0879245195214ac26845b3982a17043bc442781ce0394129819f0c12077c31e863b0a1619142928099084e12b45f589e7021e16d42a18c1b04762ddc83a442781ca094c0cf86090132077c292850b01ce0e1c17a863b0c1a181c21384d1185e492411e8ba521da312a268c0e70c0e182404c81df0c7a18ec306810f0ef2150c2ba84d10b66492463a8a0316b6161c11d87cb03ee43fc94045b397662754055886912e913460ef8397064e1efc82a442781ce077c31e863b0c1a2fac5fc810f24921efc2a1842717290e1e0728253033e182404c86070d4a039a183c6af2359094e183825301ce181c2df86a884a712ec183838701ca039c0ef863b0b660a7c12984d08b6718ec2508bea89a312845f2438781ce12ec31d83870d7611ba1c3c0e70b7e1a42183c0e705ea125c1c384a102fe0c1c31181df01ca183426885b324922c72268c1df0ba21fdc3a2817f05da0c12183c0e70c0e0c1c89b80ad17e90c1e072848b08a2077c2e887f50d8613441e587f70e8a1fc43c6858d0976039c31d86230d3a1aec4ed8b3305da07dc1838ac9046a17fc90e94ae8b6717443f8878d0ee20c9ca4d43878942039c31d8607070e44dc0568c1a870f125c1c3863b0c1a2fe49248b94870f12ec31d80e70d3a05fc07281df0c7a188c3068607064e258c2908525182a2fac4c88519278a0ab421f944724e602cc713433ba29e472219cc23b0b5e4e2a192c647067616cc50c41e7846a52b20edc5bd244d039e30481e70c763bc419281df0c761d7c30481e7196e161c07380e50c4653c46298c230896191ca1985ad122a1f8c18f879303b50c960ef863b0ebe18240f38cb701ca2f748768c2283cf077c192822f239203942c6934d033e4944304863b03ce3564492892305da158c19c41e783be039c1e0832523924944304860d03ce24641c341e78c1a077c19280e50b1a4d340cf875f01ce0f0411791c90b9a182431e860729e20bb481b9263169e079c3e689ba8d9708ec5bb45cd8c1218345eb8c7724c60bb45bf43258ebe039c07287f10f1a50cc37d86ff0eee1bec0ef858d01ce1fcc3c98a5883b717341e585a50db506762c685cf0b9a032ca9a81db09f20c9401783c10d9a1d9c1ec84510339115622a866e833b16342e785cd019654d40ed84f9064a00bc1e0947d0d9a1b2c37287670dee0f64245819d0846001c08047778c1227a237fc609189a53c461846fb83be163407386230fe61e8c27c83252a6a1fc43c687930f5e0f043af860901ca09ac5eb86fb17a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1df440a88a71112100c83d84450ada181c32e86610d1a2c9c43086b1112e149c4fd48158efa12ac453477d9136012c022805b00ba1ab43a6810f164e152c44b85271cfe0f1c83244538ebe223c223889f0efa22043a494f11136222431284850956229c3a6810f164e114c44b477d8efa205445348699cfa3c2c0b58f828efb1df444b887b00ae017434b888107de0f3c40f804b008a214e73c83c720b520c631284528efb1d7c4478815114e1abc3be4815896e22023dfc7fd0f6f1b04281477d91024e1425988848eef196420187048ebf12eca0f445f80ba016422f474d8b82195c40e474980b20174231472b8c4a190ca8246ff8b1224bc99546f78dfe110c37b4705808e012c22246f78dee1bfc3828721896a12dc5f3470d8c2a5542382c14b12de25c489e46ff8dee2dfc25b8b3a8def1bdc37f8b6309422cea37fc6f70d2e2cec2598b490df702642b346f78296110c37b84b311f623f489e46f791ba236493346db8602404a365c0e925211b0e025947a8d5316042b78a4489a3306425084d08d0b4064755841b2049182638692b289a30b6426887b68ba316e4304458585863fa22b9c5a304064b8434a454d890e458a27dce7b09fe1462268c4d1196a12dc60c44d18d2e026460c856709663122179c71b144d0b761b5834c85b3134462d867d126624c416e8c930ae6174416c85850b1a162464182f319190b662e884fb05b22a4a27dc2dd1926153427d8b648ba30b74649854d16ca2ef42c885d109f62a4a2e8cbbd0ba204fc16e8c930a06282c3f590a30d0917de072867d0af20e4c54145d1926224cc2688c5b0ae612e461c84b3180112e6072867d08061964567897485bb17dc2e88bbd0a9a2d94127826b09a2316c3549261291a549c93280a50c46426c641831f06e204fc1998025263e07d416e87310f4613f425c8199192a0854a1393388d531aa4a468c830b0e323435585728ba317442c7948d190517462a68b6505d6134462d948d19060c9c1cb8c010ba23254a138c8d07d60f3c80a9529066917462a68b650ba21d22354c57309a2316c6008567096630e2342c54d16ca07dc5e944fba9d6282a19dc09f07750b6627d9527063e0394a5c8c93126224cc9dc8c830c5a15345b282ed0d0a24c449993b9190649a4649854d16ca121462d952724ca0dc4199831505da427409f833b0b1a0b640cc84fd0efe1fc48e442d9814a15345b293b703ea0b62342c93112664ee4641858d014a03942a68b650d1240643f987eb0f46428c27e8199042a4edc6eb8a0b06e2037c8e28b0304b22a9414682bd00e518f627684eb0a9118ee281919f1d2d182639586090bf24252304d0fb0bea1caa301c5890d0917de9348a928ba307dc50545cd849e4ad41778631152116ee14681e5260116ce0728293051e07ac9114573897232522a6c9331262499c27dcc5b09a312b460044b9896e3002041c083004d115633e8f72874b171435c43258c0617f42fb82ed053f53245a294cd0d090a7663f8c9508923142142c0e5006e00d41484233a326463a0f3c0e52a41077e1b7851e833b147c1b7851881cf167cab340e5833a12a41198285122203940ce844b0c8e077c31d862301ce0a742c68a57171e149414f8665033e1f740f386c105da1a1214ecc15172a14949cb88f081cf03940ce844b0c8e039c0ef863b0c0e1d3455b8a57183608f414e41e781ca0674225864701ce077c31d86230c0e08f45e58ab714ae079a142c0e7050a03940ce86090a9a0a72142c0e5033a0a1414ec49d033d0a16119863b17e62fe4072819d0c8e188c22581df0a4a19943ee86c10466163452b8685119a233c5c482ed0ac62cca128cea9083e405a119c4b30339079e65483251835067607281df050a067c0f38c6301ca0a140cf819d092e08ca0cec0e7033a0a14303863b0e0a2f22119c0e5050a067c0ce84a115ad079e0f382cd050a0674073863b0c0e2f220f3c19d03ce18ec55f82330e0a2bea119c63b033a0394142819f03ce124c56f41e783be03940f38285033e0944119819d01ce18ec14e83a504a60f162df82f70d210946324852504a253ea1d2c0e703be18ec1d283c511ce23a460a85850b1e17041628b94874b039414283a4878b0394142819f046618ec4738c1518363c743f187e50f461d144b582352416050c27d429d81ca19241e2429ba18e073a142c0e70466043c0ce86090c76181c142881f15350a16142829d03be49443f9879301ce08cc08781e7033a1824072863b0c1a207ca9e9245146e0a6c60884ad11be31aa14ec0e70466043c0f3819d01ca077c31e863b0c460a749228455146e32a4ac694d3243e53ea22ac63b01ca0674073924508aa0f160f381df0c460ce214ec0e70466043c304829c850b08cc073810f03ce067430480e503be18f431d8607050a0f1440f810f0d4249142b485a70a864dac295846d1e6e11549038b771cfe08d4112924b03a23eba22ac6450c922c4a1e2c28501ce08cc08781e7033a1824072863b0c46207c922856718de31d4acb8afa850b08cc073810f0c1218ec40f8485091e039c119810f03ce067407281df0c0e1a8492285670b4e0a141e2823301ce043c0f380e503be54fc4968bae878b1b2c51b42858c8a192457a423381ca08cc30380e708aa0a140ef823d097108ce0ce82330c0e039c22a80e5226e) (ReplayFast.packedGroup 6 0x184430e861709da182c06986eb00de04f409c8da11a3a0304364835927de2172069c06b016e1b2438780d301ba2afa387c4eb09da2b3a375cd3b022233ec08f8919008200b43758d4f01861b241a9870f09d613b40b68d1d030a090c2e28da72426136469a46eb82222a0c67d411182222ad46a74111822202dc06180bd10ed044669d81d71b2a044469d8041005a13ac2768a230d920d4c3754a238af6049c6d0942f05ee288c1614acfa88634d2564c4eb09da17142e585431b492ad60979579022304441528d9492c302cc66a491983ae07646a789191b491bae4b094431b49044614b86eb19f6047c0718ab502212afe66a816b1a392ad621484ed09de10b42188da116ea3672541c1770fde33524b0c35312c20d6c1a68d9c92c7368426b8da6923313ac27694151b4d21de66a92f1198521768f58d9c8c0702ec0638cd08a93149429184d081d703ac0b28167199913a62e791030c050a16274828510ea21dc2b5860b0d2a2c6c4a88ac105da0bec6be41cd89da13c40f181cc84f309e455740eb99f205c46674087806a13c4277808701d6009a142c2850a923582142c54909d60a1448c801500b2475c42e810719d124661429421123225fc55882eb12a22e1248cc2f112c50a1648c883b0c3a24642bd828505ce2a0c17689c29507182c2b58695123228b2142c60b0ad60a1434a8a2c850b152430e828505da52844e1491989d213b427881d112320be469c81bb156a35f417694211961246630e920909da13c427481d1150613a4276891903762574a504ab5964e06ec4e14aa799ce33d2549ca931b512a465488d1e8a931524274934727d12a4e6dc850d1a7d2a4668a850d1a4d2a0e17f8d38941f283c678841f1b79283e20d841719e526a66d084191b4525861b083671b41237e6ce84f71a61152646f854909d215c42b58961141e26a24b1c85b05da258a507ca0f28421ad2507c8df141e1ac45374a0f92c2237c2a484e90ae215ac4d4c5eb2af204d4507496191be152427485710ad604f44d48961027a15c42b584d32af217b24d4c13d09d20b24038846692c355e42f5493f89a6119a48cc87712c206ec41d48dfa842152446f86b31b91237e48c9421006e13b454188df127e363c17689a90a4625844a88b26927f13ac276893e950713ac2768cab1942149426849198ad6182c34a86b3123129664b88d26923315242758dc91b4e34dc27b89191941152627684e903e613ac9778548948b0deca62806d0c7928861bd88fa92f715c42b585eb0bde35dc466c1f3119923ee0f8863c919315ac305868c89d3508427448c799860e7c6cf44e994de13a44638dc889d313a44bd88fb09d613b40f993fb0a9223341bd88c9041e505430e860b21762882464c1f3119a15c42b588c8944f0bac5c24a1985e20bb452649638ae215e430e856b149a2174a5148c994de17ba274c97b0af615ac27688c912c60af450c8283043613a4a388a2689d329144648a190332231c2768d8b05da26a459384e91705289e27584ed144e1522522c8c91432231c2768a5928e2291252cc2fd1b31291646484eb12f6258c50c88fb0ad615ec10d82bf1306267c14184ed144f50541bd8a0e94434f9c271889a943315ec2b5821c941f4fb467b496392f623ec308857b0c3a15ac9fc821912c6450409782fd057524964998c96919323240bc897b0af615ac6968c25043913a62749534919328644bd81390c3a15ec17388c711f615e42b5814b043a086ca098a0f22ae52846e191311306249424388c8943318742bd82e712f6231c2b58d27043a283e27584ed006e528402e944294171914a5249fb8af615ac10c49e986f618f24ddc1e30f6526b626a935e933f00dc0f4916c869b13b427784370699231e463897b94de35da4a8c5710af218742b594a2918f14842b588fb0ae2231c53785ea918f267c537895109da25ec47d85210ad615c42f480df03de15ec2758d8f05e20bb44d688c7054a43444dd85251705274e1b893e8935b23ec290856b0ae217a4308861b0c3a13ac276860b05e2231c15f87d100e646241bb836b1b82110414e495191f614842b5857114de17a40f784eb09da13c464e89511b6614340e58d4892a313ac4a8894f01be07bc308861d0c2e13b4305836b22d645a49f891ea935313ac4a8894f0ae215e430e856b05da528c5b9497b92c214944bd49a3a38247224cfc4eb09da329c6588525197125f627684f127ae4c9a4b8d3f31a2525be23f8c7c92c715ec2b58219048a1eca49fd55d194d24ce4998481233924ce62f848d17690cee2bc856b067524b627884ef1259248e59584f891f723ec49194210d65248e44684ed124524b69e69148924724642958523195d246627584ed2aae3292488c5cb1ab5242e6a68d18911734746618d0b0182049479047e78b1a0494060888b0fcd23ee2758ca109da32ac268852528421acc44648e781e25032288c6450c4e149491085108a8f0dec2a348df81321ada46cc66105ea1a92466c3790c79231e5578a9f0a4a2a9a453c56f0aee17aa44fc3772312119a44dc19f05b122267c184c720d9133e7c19071099e41b2442c025038e0d2a43fc4cd099641a238bc7170fb5218663f8668902b283c344477d8d8a427a3afc6070c1a1c1238fc71f07dd114e02c805d08c6226c229875f111e012c02386291102)) (q (ReplayFast.packedGroup 6 0x3aca92459b9e7209cc7a7457b9e7a3e02278c03500723a947f8841f200910be32c931086f3224407d889c85bb1a0435d41e792ee21d40f380a304b6228a0e6c63323650706328943282231984072825908a903ee31c859a81d7039412c87d081931214176860921f502de25a84b71195014625784b7119d01362c7937a800f02040018007009a33e40ab8d01083e338a027c6430c5e1e44333404d800e020405b804f02ae013469080bf25e2333a026c081000e013c0ab805102aa341407584eb041e000c18f815706f2296430e81550af60b9c68d856b0c161a5427689bb009a24645488103164e2a641778c9a80a3001c027808102ae0144a018d1880a315ac2bd8216809f001c0408003009e054c672841f1a49013e00380810c36187407d804d009e186c30e80fb0192001c01980b70af2508423c8111017e02f402884d506ee07041bc897d039a05c468841cd80060c7c276885d23160cec884804b154e107c00141c182e23422088c003009a332c20f8cd88193283c001405182e23432027c0eb1a09013601984f109de1c3a003c603018603240038d510006105c6aa4007956a0324511811105ba180c05c8081016e000c18f84eb09da0de44b08007052e073485b8cf9199e348c6938a911a3e10bc61f897123f6500c0ac40079376258455a83790192288c08882dd01020134028804f016e000c55f90b71a4634545488d1f061a10bc1a086ed0ea6001c0e04abf92c20b7404080b7216e33e24b0cab501023464a1089611aed288e308861b1446110255acabf01932ad430180c50102348409d82dd01912ad605b82dd26760ddc16e86030186020405b8d1707e6179c69442dd8c06030c062808100060c7c2bc856b09da0b745648ab509aa044467c8d171a3e34941bc89bb08620e8454883bb173d2ad6062808115692b2655a86110c3624642224ab59a42135c6dd42dd8c22186c21f86030186000c55a8abf15ae0b7456484171a010b7600184ed1aa20de44dd82dd1b7a35041d08b9e95af000c18f8acf8af215ac1dd4ac98186020400184eb09da2b2468b8d1f06f226ec2178a91173e0c9c61f4ac98006136420b8dc6957f180c0628db50006105c6db4ab589da13bc1a84a2386d64fba301ccbd016e05cc0bb8cbf23f632ea064c0b70309020604080c1017632ec88d94068103020406480b725e1020605d80810c0602dc66981ef19be179c124497d809207348b4897c810302048a28602923313b4277949486f30de448c46038c060334511461789d613b430b46cf86b61b3a541c1f3227d24f627584ed0a56149c49e46eb808e1baa511c0c7018233024e9c043008234f2488c9111b5d26a65aa86b28f67074c3d98d2a8193032466b49639b7e508c6d8496189b2179c35d48fb83e64322473c57109d615ac276854311f617ba001c00313a6239c0014923825a061248cc4eb09da179486d49119b7a10bc68048e78af248fc27584ef066923366e489111b75231e8c6919086b318b42c6892285bb0b74215842d19f90b766d6843119fd034e09692c68107011c0788082810f13646e3407587860f1c6d44003800633ac0438d0b00ea054468e407580ea239a043c07502ea335203ac07519f601140018ceb010e034a03ac8cd1b3e01140018ceb05ba368c1ac84bb006a03a488480750102330c46380c5012e1b7c3b594491b3a0d361b6834c919b0b741ac84d31b4d034e68580d302ca347216ec0d31a3a0b7468588cd02ce446c66a42dd81a634740018ceb05ba239e0b78cd4919b034c26e835881a7368c0018ceb0af2186c2bd861d0ad6055c0a884790776342c6c0942105ce034c463888b911611b41768b2091172ecc0a08b2c81a7034c1ac48778c22186c023804b088121769898c8b08fa31ba378c6f105b11c3e02292948de313ac27693f68dd703a488446178bc2150a1acd4210af215ac1ac83bb1b46186c239918a86b3368c1ac8d0b08da15e430d8473000633ac2bd861d0ad6182c0ab8d1d1b020b9c34a84c116a20bb462e4359800633ac1ac815519850d662bc861b08e6368c2b5860b01260eec34a918a85bb0114043411189da13bc16e408389e213bc01980828007000c6b440fd8fba1992001c0fd0006368c20c941b1b4103f66d3800309a626a2069c4d91b4d000e06986f1005a03f469d80410c2e000c6a781d706b2347409286eb044a3354066870f06b203f469d80031a9e075c0208111005a222a387c0031a9e03f469d802d0082034c378861703ae0d6468e81250dd608949038cd48dd7367c5648111037d0d6606986f101fa34ec30b86d70af215ac1ac8cc302a650846d183b3229210644b1918a86b3024c375809a8007034c37880fd1a76185c36b800319aa0d64661807701290d661078358800703f469d80d30de2185c00183588dd7231c6d14003808a034c36b803727f2083c1358cc30006503c08f8d0b11ce33ea1acc0d30de203f41ac8d3a8c2f367c06580c51a9e330c10783599b02505c697411186a61c3a069c0d301fb07943d940d381a634ec0888cfb023e2464016804106b21b2405b80a912c1034e0698cc3006634ec0888cfb023e2464016804106b21b2407e861b0c3a2a0c6a780c7017a347466a80450102054c6a2435989da13bc1a9870f119a36941ad834b1b39034e69d811119f6047c48c8041005a) (q (ReplayFast.packedGroup 6 0x15a42bb821c8017180c005400d96c24cda005c05f0356003442a800b001a03ac42b80330072003c2f280110b220ed44204011801a0b1c41f80eb10ae0bb4008400f801a0b1c41f80eb10ae0bb40078011a65603ac00688570c4a00a43f8878d100e0b1c41f82ed0fd6428c53b85ff0cca004442d943318fe043c422400f81d600cc2cc80370432003442b85910d522102005c011001a216c2df80eb10ae00cc01b800f109a002c3ee86c123920bb46969195107e1664861400b81d6003442b8855001e2134316858d0052004442d880700c2017c00594d3107a196c01a8849016206140bf8f6f1c620bd441f8175046100d60068011047a216a014c00d10aa0034290800f109a004442d8525109e195c11e88490942210a006c0eb0022018402f806300ca0b2c006883912fe0bc401a8521001e00a48b5403581d600444bf82f10c6207244a7804f00690726075801112fe0bc441c8029a3921fac2cc90a32872228c0148235134500d600880eb12ee25fc01a803912ba19143338a6f0fba3fc475286c1083e1a1a014c033006e471a007c03700721942006c03700720034328806300c20b2c1168029001a07244aa800f039620bc4a1858d0f6221bc0fa94eb113107d632d82f52345072641782f10b7e003c031804f0cae46ac4a181c923921fac8519439275e2262006c06300c20b2c11680290a4200340fa8942801b20bc3188061001a003c01b803900c6164c027850903962554303860f237a21bc15b82b302320bd4087889905b2122c13641f5805220bc178859923921fac851943923762262014c2f10c6207d42c691c90fe61fc43d1871b0f1a00a4290866709f219bc2ff8276805307d401b803900521abc8d4402983ea0bc48e487f10f1a1c6c318806100be00d4019800b006e00e40588185234e00a47c78de31fde3a8c72a866f033600f41af87e6805300d40198029007214cc298822f1d3637747258125018200f403b919a845f4f642ff8c7f210507d601b803903ea19440fa82f1045e249c411806100be003400580b1030a05fc7a883050e7e569c396811728720bd4448422f8b7e00cc01c86af275a3fc46f288b3074240120fac1f50d5e043c01a8ea500723fc4030806508c6106c80041f583ea1484178863118fe23ac98d422d81d620d42cc82c7113a0baca1c90a30e7a08b41178fa3046a4c8a117c0eb12e620d4163889d05d650e439790a30e7a08b4290822f270a2402117c78d0c561fa2116c0eb0d5e46bc18240eb80c603ac0308603059613c2075c0eb00be00cc01b80630d56092410a41f5833e24c20f3cfdf04e63a8a075c01101d620e4142805f006600dc03185a32a2a465411a82490bb2430c30188a32646216a075c01100c2018c075885b059607d47f040eb802203ac0f34011aa2a004402f8063049107d601a80371f2209cc75240fb849e1fea008c7530b7200441e0859501f65454a09823503ea080c44c8379045e190c290852512722c9c40087ff0e161e3411681b71e864e4c44140fb80221d4c1e085952a2a00cc01b91950c0603ec01c861d109a2154321893910021a642f383b7108236441bf88428d33545411a87530b7200441e086030c3a2154321893910021c2c87981b7001220f40309141059a165434b868d0c0e183c8bf461d846a4c8c3a943c1aa2a166411a94130c06080c42b9323113908be3a9801111320de432186270e2e199a008c0110b4a00cc01b80391aa50326177805480231874064801111824f2c3fe83c1045d187600885030fd641f49e5879081930044064886310de24bc28140c98c5e032400885ab006a00cc929848f090a22b40a5816087830044360933681930f0440780110a061fac83e80c8878300441e0861d2396217c31789348c3b00442c485d0878300442c483c10ba30bb402a43c18782004428187f30f2608ec5b3887c878300442c4887929d608be075884081934f2c417405583ee1742027c59307810046064804f0c5e0044404886f0c8624e43ff87fd0f1a1b0430e8503045e218c376886680231d743178011105e22642dc81f705da473434c85910fd6230495986ed0e1d0046075805500220bc4176883e80ab202c2ac88068023190c3178055001a002c00885b9127248dc3fe858d0b221b0498d889b1f0e21e4459855916d221023aec0eb04c21d4c3ae87eb20fa24e43218791896e23823aec033006e140c3ae82f11082080c9db475d8a064acc98d848511363e1c77d88ac8ea712dc40942c78b3246ea064c82b01921fac83e89390c861342064c82b0b72017c01c806309a2190c28188bd0492549c897891701922252027c04f00be06ae03182492a29013e3a98063001e0a5c0e4864f0c5e00dc01c82c7105e1f443ae889b0fa6203c2478591009e44843c88521104e4e4c2838f43035623d21e0c037007227da0d5caf9078206ac40b47d18b2e164c407882315f20f0440b85210a4a3d0c41342c78ea60b1c89287fd0d82140c3e8860310811f4601c9526858f44943fe86c10a06193c14b80610072018c13582c70fa2549c46047d18ffe1e343178035007219a422387148ea7180c257881b108e16e4178907f046a5452387c4851239173e2d585ce8ddb00cc01c86e9871a50a2328c5930a0d187601b803910d621b42c985070a42199a01fc03f0dd118260b98dfe8c07) (ReplayFast.packedGroup 6 0x249c4a48e1d02d63b2a511caa51446221a466c23b2921151e2e284ed09d6151c4664a2382ce39e24a4c16702ca38421dbc9491e3d04265118109076e474a032c0651f7d2a967c28f4c953f05bc0b68e0e9533478c23c43b38ad615e41d94a97904e0a3a52fc3732ad101b6038806c94b301ac033846294930dec2a5806d80da118a523cb5508b9288e0848ec892e310cc968846286b70d6c835406580ca399a108c9711ea9082e10582110b0524c66488bfd19220f3c5db48739fbe0c047dc47cf8ada49da3e2c5690f8903f631587cf01f919be2958527178519b64398930869f0db41a745f58cda17d4337408b811602d2507d44f289a053a504ca5b14a6120452a420d84260832448c23b112127de2e28a5f0a562a6245ec8bd05b10d6e1b0835b208d166e2cd8e8693c338ac1e38f7493bb2d1c6568c9a80833e2474e82731fb100f60218041007a38e24e2c1eb059525de00e897693470dec89c402b805a00c40158dd28a5314a40c9905906aa41324bfc16b1cc924c64988e8692fb007c960452d85be18820c9c357032514a629685350a5232624bbc021029d25ce0b78dfc92e33f641808fb292c30f1c7f942a185420b0a439c12510e52576a55802692af3d1c2e58f5a92ab051c01341dd9f1a077480149518092078c039494f9e9a39140b58ee492933d340b28ee4928739ac7b8816b1df924c6092811f1d9d02e606280b8925f07a40f7828a817302e46fc492d8346097a493cf171c6605c476e49219cf205ac781491d9bea05bc0b68df290e7048474145d58302060c03945d3906e21cc4f089828a9f17542a785d289d3162431284e892333ccc7bd81651e05245e7f083011eb922462e293bb1122272a48ac54b0e9a01ca1b4c04b06d201ca47ac04911e92406786816b1cfd23d6413802703220a4a367c0430d9d23ae5b58bf691c3125c5bd48c786ba51ca460c2ad022d09de86c80e504ed075e7d281d71f7522f626883d507a22e4a459c62505e223ac9954277886a09da456c1690c1322b40ba8608915b384c0bb8ec2913b22744568def073637aa456c39d073e414a451ca4f138a2c74a708b90913f391478f81711dc922768278ded074241b244cc3c3077e39c244ac62529a508b609c80dd0459110612782eb0c621102398c9490e61042608491d302ca05ac70d42b1808e012415846338c66428476846378c6618dc54f489194120f3c4ee405f80be4b145b1405f80be2c8c1e88b1c910f3c7c79985cb1e6d08ce25182329107128424e8bec90fb128c5804879a326231c1198c5e90eb190c391450b8a1606ec8538e3d240e02d40598f190036019c06781171e8a059476f45f7872217da437d48729a1218631488608f3715243cd935690db01bc83c481d903a255a435c2012909219e0f781eb0429218e2ca85bf0d5617a216ac2ef05a9217e0248191107d1d2e12c806289fb07a4031426f89ca09cc137958509f915361c1854d090e4ea2189c1e10e9507160e2853d0625216e905820304b64a8c2cf81b31d01215e33a8ecc8ac3158426e4855805600c424183830b16291c427c3fb27911baea0b82730dea1b94080400b80161baa426c00b12a12126005892c908f002c44f44b9801612e22fbc00b0bed1b0e00586c28efb002c3be45638016158a362c00b0d891c76005871c8f2f002c3cb42c580160b12422c00b2ac5210e00590969083002c858483f801654ba41ec00b231120e60059178906b002c8ad482f80164ee2415c00b296d209e00594a89047002c8b4481b8016499a40bc00b2799204e00590ac88f7002c23d480f80164a5a405c00b25ed202600591e8900f002c7114209801608223fdc00b221d1fa6005917c8f73002c3dc47e78016444a3ebc00b0fad1f4e00590c08fa3002c85940278016009a039c00b00e51ec62df82fe8f23023c1ca47798cf632023aec00b06ee45521d8c071076206bc19b422b8d2e08aa118c13904611d4e09991568e1b187c38642cf805e0b3a119c4bb0465199634b87788ca318b4332414d8b0e1942046c08d0299062e319818a8503163c140473b8b1e3ffa0eac0e52179040608f8100831307540c4426584ca38fa38bc0e515491c3e0728acc8ddb039492d46a981ca4d6a34cc0e526dd0a4e0728292851f0394147463f81ca18fa343c0e5265916760729582882b167420a46658ce229222c9c593110d19462d491428c97039485d4275849e09d230ec627122909b6318826c8c0718ac86e453b8c4e541a299c62729e514262bc94988a03502c00144f98b163e6a0f8c00b06f607c48be410181c60402278cf7102de39aa16ac6c10e5a093c9a9855705a91106326829e85770aec15980f52a890f0678581711cf90ede0b38e0c871f11f4245892086f31224193904a858f181c30684408523128c44d428d893e226a103c05900ae06120a6c00b040e053213bc2ab0c41097e072829084634bf40c2422f854a0b0a116c00b1af1086609b94e883eb198421d41cb85624ab415a41c99bae4d0c1da82190a0252ba0d5c6430c9631b20c9c35d06ca4122075c78d0e4a192439d82990a422a5a032c2251f51018e072828c80c3039412f829280bf0f541e78b34809f168c01cc2150436064c0da4037801642c491f4035a7ae0ada019c62f090a480451c4029803e0e3c5dc93e10775004629d85e8801f)))) (q (q (ReplayFast.packedGroup 6 0xa1e2d68527050d2b0e5c9800915851a362ca86b10d192f2e968881284bf096412f49dd93ba563a466c1f711992f269478a4c935726ac60f4ae19842028c57040fd849e03f25e3c3170f212ef6315937e885b10b42158efe81d709340754bb9849a56225dbc56d0aea17a2463c8c71f812c065b48f1088a311445f444bd897a2c024a2c45112892eb62448b97889211445d14b919cce3be40b88f2e94f311442248a788a83219c10a8283059514fe2a0853f00e501f603c807d1b9d2dee2b685750bd92dde06e90b68b2f122c24488c48773165c1dc46b78c1e0ada14ec29d0d6d2dd60b68ec496d715bc2bb85ec96d305cc769459b841e166a36dc6db1f811a160d0819684a30944342487d90fa30f42598c0484a3094420b84191d4d0cd619b833500e250c25a3ceb3205d2cb620f8ebc96575234934804e962700840834b019f9613147a54afd871a0faa57cc0e526d91e6e2d4879a8dc7122c3714ad186e20dac18e40e18142038253ecb2d17b2002456844cb956a462a12bcdc71b82132c69442339136095c119487f96022caa12bc81b04ad1ca657e8b46853b1ae434942579626095c07284a3093a2d3c53e82eb053a1ca2267c87f099d2b6e57c8ada96272c4c44d4b658d6a249a5a3d025098a3d92589cb130d6a47e2595cb2b098a131c8334b2b9efa130c7bc472780de1c9a58ac201004d21fe43f8f7f09923dea589c6b515f12c0625e84c1097e3dda57ec4bd09823d8a57cc4bd09823dfa56dcf83098a41c24bec5d712f917be2b685750bdd2b5e57e80a316b924b612e892c958f2c840048ac683b719740ed4acd80060e841cd8cc4959311f42448bb091cf15c42b588e70bd12ad6001831f014a2b3a4eac643049e357c841497d8bba160a4bbcf011e1a143476f495d92ee25f4078895c88ff11fc4e4848113a90d6e1bd83770bd9064e0c9835a954f0dec1bb85f0954b0dcc58a436180060d841aa8db0939f273c65c48b192520c9c4584a9f848a091c03949e393c62b6c53491bd182129265c4832717e1291e5d6832718c10ee69a185ec87170ee41c5931694470f0c1df8e289113222425f84c11ef5240648095aa934705d471249739cd63bf40b88f30915b1d3c1a04609915a18240b689728f2f1c4c3cb4971919225c46e3454790a6151a362c6c5056925c6424918a813f18948824029813e00a215dc61f05751d467028750910f429c443495783c60922456c13f1159220e25188828c67120c31949498cb2199248cc2ed2a71201e096915689731ddc25c471f85be201a2cfd0f50e3d07262cf81c8902b18c440a42c58b4a0b1241ac581106924060b6816f1c19231e57c903a916f22dc451c4a311c10e3e1c78937090a2432337d24728c61112208c607082112c673e83c320d90db61b6834a894f3bac0bb8e52869f19bc1a744a5894a12c425584a717d112c65fb84b1185922664ab8f54910f47cc0e8825d00c504960928ea08e6f1cdc0b4816d1d911cde78a81731db10f961f28f1702e63b721f2c16916550f6699b921921050d3e5e78bc680472b5c0114097971212145ca402388ba008c09b8a47012e055c0fe409788ba291c011813703fa008c09b846306e6291c2e29245149252ec22e834f02a2516425d92db154e2b244438079012d03d6566905681832cfc1758a6c80472b5c011402b87b23cca011c0c1026252ec0118a47018204c48a3865b0d4253a4abf4023818204c4a5d80c1228e196c52394552ab21a8401580cd248a008ca1f82a50b8a52b44d18a9d110e2a9c1ec90070b962522060c02b014a291c39b83e50b8a03d4060485382de05b47084737948e00ac1f280cd168a1cdc2a343e58b8a25c41f243ff9132214a1f2c02b01aa04ec99d84d5148e49142e28a49005603345238ab5154e2d1c20f846306e641542e58fc4817f02fc0658e4480570f94098890100550f964518a47005611740ad84e107ca47ec1ff95a6914700ac09d945116011be654f8eda8a8f3b740bb8e3280572b5c01540f586ee1be2015c5c500560ddc52c83ee805700ac3d48a47248a17145248a4701ea00ac52c91fb12310306270845c805703d452392450b8a0d3c0608131287e451ca749455054a00ac156803d14922a9455a8125118e288a060ca47248a17145248a47018203d62e2897125b6514452385c5248a292403685470276118c1b993c116ca4eac96e80f529fe1a64589889d1132228a5b2caa7156a2d1c44e8899083e2e4c5c7852720a92d86605852318252d4632d82f6968f3c0c0bb8e78968b380470f4b35870600ca589cebb20da107c8274acd878e39d21ecc1751cf1025e5668ac916260e7c04b86df0ed6064c44c83d8965705b4765490188c652ec4804b1586ee0ed24fcc5c504912486413829292030dcc1da40c1954a24044a785cb124102ee05d80c11b9d11fe246847f1405272e50689f9090e272a206d51d08192c4e06280cb017e372a490c9211ef52c0e18a840c960353a41da48c79f7608fc6f28ff1118e3ca210dc5a504352be62e5904495eb15a46c34adf841e1e3a56bc5c512e12b3673c8f3302e23c0a1e0c3c11e69245e48b8fba92332a94443816512320edc2e58f0c957f2afc7b84ac99bb237c42e58dec957f48a47984ab59d2a3b042e58eba82cf059c7354aa7a0da3f442e5907492933a5420f8fc4924f) (ReplayFast.packedGroup 6 0xd6a0deca451b861bc4003813b00060c7c275846706ee0ecc6db80830a020f541e68c088077002c003896302ae1d4c4fd94031ae100c6096935c8017001c00185710ad6021c005803b0016021c4248007000615ac3058031082e30f4663815107421a544268d0f11163612018c00702ae30f2005c0810976001c0018dbd06be002c2b5860b0d2a26a46e3400b801617146db81bd19920e7406283dd0eca1b5c01841bd800636f462f8006810f001c001831f0766136426a89528077135c26a803b0bd231940de4081800e135c6e3403b89da13ac2a1800709ae13541bd88e68063106ca208cf300f20544688400b810e001e2768081001601240258451000e3494548892b284225642468ab51175001e55a8007001613b404084eb006218f42448284800f002c040835d000e10a422f40318016114402380451905001e228804b06c2011c00380490076000c0188d011a8636bc6e1812103b20c3428688ad0d7d002e55a82570102002c194889a8017095c0058081288e49ec4f48d27067632246dc433b899a226a12bc00b0102511c93d889b04ae01cc1bb8c3284af04f46b8400b8102000c18f856b0c16095c44d833f159e002c245847d187a4f548a4869509d613b463c885d0a4a319a005c003063e0cfc5678dbd083633cc9ea833b0016306219fc08104ae226c19f83298912000c27584ed08fa0d344248328869b2124564433f8102226c69284c51b79095e12b80811b862124a1084ca84af0204001831f067e0ecc30b825711350cfe040833f0c2e25c219fc08127c6226a040c6110c3602041a6833f012d0db602580450c3618443828451008e340c66d91971b61025e00184eb0c160d741b683e3012e123c193868d12990db61ae84510096012400186110ae2250462d893d082e350440e435d90ee11440258049008e13b46e18d431b5e2444494434d8102184430d80d7067f1c143a4428589d613b446188bb0a4a22d206bc003063e0ecc025804710ee30e448880970736105c6da40978096114443b8c39009213b446188bb08963502040d42101ae020420e8097050a134c2b585710bd631b46bb42858af215ac27684ef050a1c4414284d30c22000c18f861b083e33dc09b94bb088a0cec005428589a615e430d847306b906f6041888c81af020427684eb0a8610742698a2112f5025e20e808109a6371a040c41d09da13bc1b6834d037a000c18f83b309d613b40408d271a42347c1cd83bf171e2e342928b92810713b4275834f178a15245e640818af215c430d847309c20d340de8003063e0ecc20e861109d615ac276809718e21abc2f6828501022b341cd80d7041e34cc27b833f08b61164222895101062a4c686846d18c10cfe2479166810315ac2b8834d0af2186c23981bd00060c7c1d9809718e217b427086af083a13ac276841f010233bc09b833f08b2267c69989bb09ee2a4c5e1433f850a000c27584ed094a459c2428329948e14945d5408180060c7c1d981bd069a025c2b585710af2186c2398c710bda274c27086af0b8a020469a841d097600c464087670652116c22c899f0f6605ec3664329850a17142d883292806213417e8d6686530a142bc861b08e6000c18f84eb0652237c5f18baa865315e430d847300060c3419484a5077e149419f45b18006107c2bc861b08e633b48b383bf090a2e2204bc5790c3611cc001831f076636e46d8839b077e025a1aecc7111190d3620e837b09da13ac5109443121506f620e8d25010216c427081bd069a05b468041bd800636dc1ae84bb1b5e0c341df8c070b8a1abc1ed82850ece1d1c25a81bc980f36dc1df8dc300060c7c1d98447097613ac27689dd18920d3c1938c0b1062301a624c003061a13ac268833f0a4a30222d8c4eb09da0deca218d70883b254c62486af18e613741f194970af2186c2398285000613ac276841d082e12948b38669090a16c45234c839a0605ac66d4c8187360f72639c9531892349426e85e71aaa0c046c44c7189d613b44ee8501091e12145d54c5b8006105c6df4c499352254a4b1c00318b636f24a9c0031892371a4a0c87708a2012c02384eb09da23f44a089530a92258a636c0df06ee208a458c8770096011c00184eb187222c42cb891098cb0e6c6dd4c5f82ae316e20d8cf29893105c6e04c3d987a000a4e9c9bb13a530f620b841f19e130e600184eb11560c9c47b4c339b6e131c6924c2183da018a60ccd251a22059468043f580ba015c1fa4c0d88ba08ca53ec595273124a628688f88c7b0b6449485251255114602e805b0c79112622484508117022c2c1433f86ae0cfc91e83da8dd329f45ee43e187c21ba2602c661056d1c46862834a8cd3190c9c0866886530d7419483dc8d9f0764367411f823e00fa362c6610d891bf637e87109803511c2674a238ade46da092c1251eb10be686182f8839719840e5480b887a012c40549e18c0e183421f40f581ea0efc1e18e6e81c7288c4f0403f81c600fa0e8c1d1039e007403480b095c32b845a04bed841e2fb25fec203221a2fb64ab8196877b0cb41de464f8c9e461c8914bd3a8422f4a5ecc20110112846293852b14212f4e10185a30f8a1f3c2c14aa19542134201cc5a500712f468048fda979f3ff42618ff881b3190c127871901b126464c88b268c672f5c3198ca08bf3149cacb85f92515)) (q (ReplayFast.packedGroup 6 0x44bc10190eb03d2037c2ed824882b305640a1c269028648220acc0a504064c7c41a90f921d644bc0f485a5065a0b9490482610f620562196c0a504064c7c41a90f921d644bc0f485a5065909e613c8a3a865b050c0a38159004e176c1de4159906a4b44124810701b64ed40ac832d12a91846247868a80ab12a402a45f3891e4542215c43108563c1a2e6cbf5021e2fba2dac4eb21c916862d086430b6a0bac07d824f0c560a7c50145b59512189417686430dfe2a140528a610b6e48dc87d85570b1a2004540870b0faa226c1f181c9046a4a044c545a18b42523405288330ab22a042da8a850d620a3453045b5a6aa44041e58dd68b2b0ddc49f4533808e4772274c5bf058913262c5950a86eb093c17585ab2a7621bc327873d2aa90b5659488bf10362eba079c49b014503ae25a80a380aa2e9405180f317461ac45d080eb174e14eca468b9c81e701544198ba481d7028c02a8b391749015602a8b871156206c2568b9881cf0154455881b095e2e62057c11d01e61842051cb9b0146128c5d340a3815e028c5d240af815e01563408054815f02bc5cd920d092e2e62057cb9b015e2e9452882f121221cfc360931a815f29440578ba70147028c4e340af973622ac0578b1f103612545cc40af97462e5c04340a381ce1aac2ca80a302f202bc58f86e125622942057c0e70146165435585bf0cf61ef42f982c3015e4b7472b81771dd9039e5d0823b17362e8c16a84c905ea2b142fc80e712d62e7c52880eb0e810b565d08b1f29c22944072926100a9039e0738b1f0e221bba073c23b02fe0c243a0878d0a66216c5ce40a38d562e6c0bf845d172e3dfa02acb1f138e2e9405180e7173a2e8c2c682ed265601543f987f10fd62e9c3c9878d2146196ca9e8a77174217fc11e886081cf028c4e38b1f05aa039c9918a5081cf2e8c58f8ba505da4a3c29080e7173e14e45d085af09d1039e947926f06ea148412c8ba3174a2c7c17688ab0b6a13a45d0920301ce0afc54f42d5974a2c7c5d189c7046a08ec5d085cd0a4214e45cf86450c4a0bb445586670fba1cb416a8a7714a2092c07345cd85da19dc9478a51049e50e4a7585cd0e5e15440cc93450f1e181ca31885928fe19145cf40a3963e2b140518ba28e230bac38f8a5089931c44264871f249a2c7a38fc2ed24d22e92264cba30e3e2e8480986af173605fc7af8fd528c2132432d92228e3f1a5c011900d2026026463f44c982f22e8c3cf8307174a2e6c5bb90b70c4a402c8528305201a1cfc2648aba8e23294438f871102fe2e6c39d82c327fa4bf432d830707de2e8401184dc8e773f541788ba50d5a3fa238fca510e223d7c7a882eb05861d8c58f471194a21c4417882eb174a522c58f471197463f5416193fd25fa08c409c94530cb61f4c1839011155a2e842938b9e8007493c001410982be057406686cb021103f632280fc8e0b13bc16146f18c5619a22a4c6f10a92286c2958a1c8de328545088a12875f081458a43ad875e0eb423f46ed8c4a4e9a362c131023250fc20584788c7b16442f5885b14a516c62d883e4873b18f41ce44278d8a109a366cef302da3d9a362c4a90d3312cc5fa463d895e12d461546218b2216345e2435fa9260d7c25794928c372bec63c80a316b5185e072951e8c231b2c9d2828e8c171664252460185e2294a2f5c5910b1a2eaa174d08d06d6525485582e88acb009c40580e904c900ce0a0862f049e0bbc34480330fd615948da45e583321cea0fbc1f72556180442b409f8476149c04f45df940608ec63a45b1a3f6151a228cac316390d2e20183e70cc24e8421f834b02261142158c4b505610d7e25b835e811752d42a340038006022a057c003015d0be600182f88b3f000ca2d420b8006082a2c1c00312f915e60018af88ae3000c4ae456f80065172106c003041909de00182768ad7000c3bc411180060442296c0030ef9115600184548827000c209452580061f82287c0031d71034600180d08a17000c37640f9800603e2280c003289513be001945689db000c2ef44eb80064d22266c003257d132e0018698897b000c38f40ef800603ba252c003218511fe001858288bf000c3104451838a20f2194ca29144a287c6bd8328869b0d34268441d8ade15dc2f443cd823a046c00d806701610ece001867b0d3614b21c8cad718f5007e00f802507221f5a129c25309a10d868b38360873b31dc2548c4c86db03c491293a102310d8662984a918f90d7e25a8bde86bb11844a1434d98ee2bdc0048b56867f08ec18443298c8a0ca219dc8f51ca10ca62d4850e863f37540b7816d1c1503f6273852701f90c362ba83931056146204bc09716ea2c0215dcb41079e2cba158c4b717d10a16321866684df09bc4d18f1084df05a40b78e1684af0ac436240d985d603620ecc447097906f630f87968017134c00540d78bca2f2a04bc16916d1021e17589d48107184c15d4081852e142a03ac65b27bd00ee31a826e80170ddc2cf400788fe272a001c00b00ba016401d84670ad6182c34a800b06ba00ec0038003063e22c41c78acf02a6452201dc00b08a2012c02280070ae215e430d84eb0ad613b4043803b09ae1354040847306da23242f48cdf13ba020c03a8487119d00ee005809701ad002ea10803b1092002c265403b801600ec0de8007027615c42b5846722ae) (q (ReplayFast.packedGroup 6 0x53c426b88a9091e2402249c8ed08d20142215c8ed0e2212ec02c805d08ce14ca146c6fb051a10ac355844f92761284476442b8096016402b804700b6017424988ed11a623743a6891511aa2394293941f087a232c227842b20bd124e35c889b00b2015c02d805d122a1264249872d0e5e1c7c47f8777123d1cbe47e877712351c7e1e885270e3d1cb63a688f90eee244a38fc04b008a41641e38e76851b1bec14688d300b2012c023805d08ce10f4388c49b11951bee02c805d0d5a1bec231875f24c11bee0258047087a02dc47684b312091bd602c8049008e016c934926105961f22379c04b009216f4a6346ef808a011c30441d78b8a015c02d823b03ad1bae0af8be102c51b96713816f02da382236ec4b71ea51b6635692448d9f190c9cd93ca8d8b4974156851d06f64ae4a6081ed2219130629c8aac83b307647e584c11e911a3e350860721e918ae98d889a8b6b0394413845e89d7169423f820517b10536a71955b02990ede37b849116ad0d46025801f06a10ca623b84750aea184c35042cf96aa49142b382cf0b7e0ca45be8b3f164e2d343e68b8086530b3c2ba847716aa04fc922856701820ca423b92070ace0c141db81790d8a137a194c7430e7e1ebc3968fed06510ede4298304859f2d54060867d0d421a9c30386130e0a3f82060c3dd076e0bac1678a7b09660302167c43912ce0b3c34b86fa859f0f74167443987ba128406044158b7e143a1dbc3dd167e0edc198c3dd06621a5c04c8b3f0ace12cc5a643dd86620bb41788697147e0f7425086fb12cd0f7617882ed148212cc51f43b78942259a1aacb5122550cc616782f105da28fc16784b714310b3e1678a6d059e12dc13f42cf85d62e1425b80c085072864513427f94322ac213bc27f21e22a1c13b8567224d00e6932952706e2029499f93d1082a00e213bc27705b2438404c427fa1c22aba13bc4a114d508be7b5897f1ded06ce0bf86e082cf3d740b48f2882433dc40b38f30820305740b080d5030902fe93892dd0cb213aa05dc5b50872451a04dc591166901f60789270805b397c04d82ed013602ec0168e3300fa055c6fd8153009238f40238e110dd638dc0d9920b014a224c31d887a813700b4719807d02ae37ec0238e110176321c0248e3d003201743758e37036602944a68331118a0c9c736407d813629cc6e7802d1c66026c73e80bf1cda0e840a88e1d00fa395c0248e3d04d60a0c36e8e36817f00b4719809b02a2387403e8dcf1cae012471e801900ba02ec13582831c6e0cbc1cb86dc817729cc04dce57009639c40248e3d008e384402c80171bf61bac71b80bf0136475ca58868f1cfe14343ef951b10a20bc44ac409b803201741998dfb008e38440248e3d0dd638dc72b827f254500b60bc802d013629cc0b1409b813638dc10783010085026e04d8dfb005a29ca04dc0491c7a011c3758e10805b012471e80471c22026c6fd802d0176031c021820f0dd638da016c26b008e384404d8dfb02021b940168121009639c40248e3d00321b3c73f822f1c6e4ca405fc0bf1cd908be13580471c22026c6fd81010dca1bd402492e91c79026e13580471c22048472b804b1ce2012471e801900ba0a0c71b8277045e373c97482cf0de60d5436c8e6d28ea026a117c04702f208ba13bc179008e02ec117c155124d075e1248042817f107c73e4043845e010c1db8f4d03ae02fc44f80cf026606120ebce95076e3d3405f822f113e033c021933b03ae3f42117cfd1076e3d340a88e95008610649398fcc83af10647e640e9826e50bca1f922504ed02fe0218fc128c24bec7dd40438dde3b9402180bf1f9a049c74a80e91f764cc47e040bf9f821bbc772934b017e4bfc7dd40bf8dde3b946ae8439086a117c072822f1f75010e1ee862b1f9a13547e486ef1dca1c4421b8fc7077e0d5c0218fd109761cbc78f8151285e3a5401693b3017e3f04a7682ad03ae1c7c7de472f8dde3b943158fcd0e2210dc7e3842909aa3f247e884bb02ea3914aa580cd1bb11c463778ee501a63c7c9d5801b02ea51a4722462b8dde3b943158e9528b218ac74a84470e211c7e1cf871e8ddf0f7437793b302ee391238fc1531bb11c467e88fcd082e3f146ae83b71e9a04cc3888ee501d21b2c86790d90af2101426d8fc106e220e499881b1866606c43a54711876e3d340a886ef82e63c7a1eecf4d076f0f740bc894f240e0eda327c0f12662245a315c4191fa10f761ee8179122d0f767e094ed02d23c7a1d6c483091e319a1a9c3531c9a0efc727435387862582196c4c7098a3fda0acc159040643ac0d485a5225e0cb40028353075a02941ee43ada25e0294101867f075a058c98c89ad0e290f760b1838b00de455a1a9c267225e080c87581a9014a050c0a88107286a559403783b527a2179c05ccadb113500160ac8203028644bc87581a9014a00147708107286a0ed41f192d0800b080c875815904ce00748979145035207a440d8183030205442ea8841000a0924357894a800b060c0c0820321d644bc0f480a5076a0da4552835309760e5c31585c527fa00146e880b901361b7c3b583dd1d3900161af8429000a193c6ef84191bc1193e03b91811fee10647fc40058c9e37340028e4c8c9f39cc20c8e748c57060c10190eb253644ba196c575065a48fa2edc5bf04910ef6267889a865b) (ReplayFast.packedGroup 6 0x6fe01c942720de125c1c84129857a06b43a540fb8cc215e206cd3cf014a168c06c843326720e2a01cc129257a056407d84bb00722a145ab817f0dc227fa094c0fb24d204a42508a68825305fc09482d50dc22742094c4d102fe12ec63f848902523d647958f7c825349cc1188ffc81f7134425d883308d208ac35c40d9814a44b4595933f1bad031e2028790802316f41f38010810f189c32182eb049e036404380fb0e3209d4094873d0fb6066c1818723018e14c40df44c79ca201ca116ca23045a229a199c5bf0c150bce926858484eb093c17582f304e900161998004897b08ec021400b801616d2249c00b09d500e60058038800b002c0024159801605621d7c00b075d120600585648697002c1a5401f8016007a116c00b045911fe0058c0c81af002c06b447b801614fa119c00b0465114e0058570889f002c54f41bd801606f2220c00b2a9910ae0058a9687eb002c49043f3801617521f0c00b15050236005808c806f002c01b43d380161d720f8c00b03e10f0600588fa8733002c423438f801617da1aac00b0a590cce005856285f3002c38e42c58016164a14ec00b10850a3600588408483002c734421f801620fa104c00b1079081e005882e83b7002c41341d78016208a0c7c00b287905b6005821e829f002c40b40f58016204a073c00b08f502de005913e80ff002c40740738016202202ec00b0979016e005820880b3002c3fd405780161fa2028c00b0f71012e00587e68093002c3e840278016009a023c00b00e5011600582c4803340e42638f6c802f002c274401582da3892009c5bf08fd002e03f8013002e0144022804700160064481801507820124242848f2762039a00cc04500a2004c00b804b008e10f426a86088017004c0058050802b011402384d90c11004e009801700b201449ae8059002a0064083815c805b190c14f4013802e004c34b8045008e081c5b24019805a014200bc017029e004c34b8019029622da00cc0131102127c4474017829e04fc009805100ae017400c805b031e0b5c8a98803223a02dc1f986970096005c37980f50ba6076c48c844111ed063e00984a3109502de00984a31255016e00c814f00261a5c0288059002e016c93088330b4652343079425053a0b2c37a85e70bae013c99a82f902a64c1a016cc87257a0ae42ee83f4803300640a7805100b2011402382ed26ba1d4200cc2cd029e00b4934893700261a5c0288019008a011c02e82070b2e0e3c2d2952705fa0ccc4a1928f0bc20a72005c04b008e002c21e80b6829f01440228047016e14cc26a811f89a6151a05bc0b70025039e00988af08a6039a085c69706bd01fe0098429016d01264778485120500b602280471202004c028804b008e26b421e80b68017015c08f800a802700b404c844f005a01fc04c810b0d5e016402b8185002a004c0a786af00b601640c782cb00a2015c024804700ba0fb41c681d70cb6544c15b41d780b2015c35781850519063e02885e70d5e175c33d805900ae01240238185031e196c2658259056e1bbc02c805700b601745078e8508e20a4c1068162831f016402b86af030a01442f385e1251e175c33d801900b60174164818f0b021bbc50795b3041a0f841f6418f80ae1abc02885e700ba44b41f6414f829e1bba03fc02d00fe042c02885e700ae017489783ec80ff0264016c02d00fe063c0eb805700b60924028805d225e0fba0ebc833031e09040eb82ed0e21075e4b681d7106d090602280471a0d063e0c78241047a052c1aa4241831e16fc02883e3002a004c00c83950c16053a0c7c5bf00a20f8c0098019031e0ca41ca860a831f0d5489b411f80b2017437d40f58096012408f402d80fe03d4022802d031e124c474418f80a2015c02e83f30b7e1a3c1f640f581ea0114016842b11a503d624580f4823f14e428d410b80a2015c02e83f281eb01140288059008e4d74434407f890223b2028c0f50a961cbc07a80510e5a1c7c39d81d700ae016c1248043048208fc40888050b5616243388045005a016402480150032011c02e832f091e140c2f98dc520da3eb478590530fe61fac41283d306420e6483e95c50f425344083807f031e3afc085811e8e5f012c022872e8e771c7c0eb8833106d1cb607a854b008a012c396872f87fe23b2396d265009603d402284af07fe233a38fc8dd008a00b4055882c8a97014407a871f0e9a235402d805d0a96012c0248045008e00b40bb89768e3f012c02283fe8e2320340eb889680a303d4022804b07fe1c44474802d008e1c7c396810f11da01440bb8453091e3c2a396c05900ba118c26d471f809601141ff88e500b2012c023805d08ce31fc21e8f0920c210c44654711809601141ff802d00b2011c02e88e50e22119c63f81771e111c4602c805d09b61a3437dc75f08c5124e05588368903011401680ab10750a3602d80590592011402395a681eb03d45aa80f5051a0114023849311d2234c10386090df622040a588cf0902240237dc047008a1824469801500260b340a78777093a232a249c0f5095a12844868777096623ca215c0ab104103d614680f5130612dc21540f5851a10ac02580450926122c07a449391360a3421584b70131114e02580470a66110c20194f108a6111446180090cc22192215c8ed11d210ac4698493119e02dc02280470a66))))) (q (q (q (ReplayFast.packedGroup 6 0x80419e40198b460ae400c403985461d2a00cc0190b8a00e40ac803d1672226c04386570b825234020910d052a077c5564087807a2ce444d80390ec6056400c85c50b4619e4a46857300822f4c8ed80cd010e4264a17886d10fd021e2e28543168a06fc37c404188664b448f8915708ce21fa01ec019010e00e40ac8143071217142d1819301420274930948d0ae6181c306860f0c46054c0aa91fb0abe06d406c950d17fa10cc96890ef12ae4504013833703a60adc08c85c30eb212945e3803d087617142a18447024a01040f386cf04ed01062d5834f02f619a402083cf16c104962e285430a52071c0e5817b069e0494020417b93ee09da092ce8d07ae0f3ca32874f0d7e05ec092839b1e75072e7478f97083e3e620e3cf3f02de38d206cc0390ae6064c050948d003217141c481590b4649840da8335041e05540a9808701b20094a1293db00e20fbc0e3834f04220f3c38a8447095e06ac5248bf70c3a2fc20e3c5a3291a00642e281b50a8600e41c4815903260284930857301b20094a12807107de054c10793db10e622620dfc5c5047615220dad48d0072056400c85c50286080c0c980a1013a4984303860f0ae6157c0da910d052a054c3068fb703ba0adc0df81c7003217140e541dd8b8a4ff40f590e307de13720e5d3c30d89071e26e90cd087506fe08c943f0ac106d69688bed21de255c8a093bf056e211408c41938072050c00c85c50cf22f4c96881070866080c2d1821d03d2011c06d8162810f00e42d180870132452a06cc5c30f221292054d13302bd00e601c8b3911360064930948d0c460364054819318fe06d4373852b0bea1f8c3f287930e8a3fac58e82eb212106d62e283eb126206d42448b2502fe0bac7b09273203d06d67fc8f2b20cd064e2e283eb117a171c244819320420bac5b741938b0e1714244832706f240843cd946326ee0bac4c840a980722ce405440d980722ce40548b39291a226c00c80d90942293a06cc2770dce1284532403980723164043c087003102a600c85c501b1021e2e28fb6807300e429780390032498430686392492243c1d582b120f6434c10f8575027e09dc04385210a4612dc6098375251a071c56e4087896e2e4c39882d68073498431c8039096e29942ac8b36807300e493086230c1a190c00c85ab0d2e17142c3852b1f6e021c08687f90efe1e8c11a87c30fc61c24239847502a61f3a043d2610c1a006492485a301d641ec2c0935480730064a4684af0072550c4da855904aa1684529403996a615645404019803200d401c84d124d25234419809901521bdc25b88db11ae29a40438c08815300e44198099003200d4257804f896e2fd201cc019113500d64cb889a803300e40df8019006a176490740358b7a16fc25d94ad062600d402792610cc21834307830b1809013e934926108fe08c430386b6806b1f1405085bf097600d4491847e807f01cc07d4035822616f4a5683130b7e49a4930860f138a198425d82b305fa0e2445b4019837e00e425d85a3009e00d401f811502260064018920f24d24984a4685e70b2a43643068163014a02840548201042e0684023836b03e902a61f68071036a085410b93350142027410083af008e01cc56840198b46218c2f684bb0226455c9348ed511460e2417e8fe3097e006201fc035009e00e425d85a3007e17b44038863097611fa01fc035007212eca13803108fd00d601c920f009e06fc01c84bb0d5602a401a807100d209141f682d2806b00e40df804f006a12ec01f92610d56181c30781dd283a0ad40c981ca83bb1aac78d81530397278423f403f807206fc35584bb007d064e98c8b7705a5053e13084cd056e064402c403f8b4649a4930948d0c0e183c01f82b5056e0bf414a91b0807f08c401f40a98d564af405294b902b2181c30782fd056a08c4433803fa7ca058a01ac4bb24f602a4233839906e6496425d803524d23caa01ac5a3097602a4233835b24f61fbc1b991ff08ba0d14a2386c30732198493986ab052e072c17e83890286080c13082b7006a06443a5821d020e19b401f40a98976117433092730d56168c38b813d026e053c012801d0402098c13a8257056e1fbc0c882fd21d608741c4820b120100fe214820b032605fc0ee8e8d0b363b642bd8e2f1d1200fc054898e841705fc2cd847d0912294a0a7c137027a01bc93994470d56058c05283ed08ba027403980a50cc249ec2d186790bda082c0a782fd0396095c1a3947e829f0e2478d8bc70889013e0df80390976168c11586ab0bc6013c22e927b298a04c4330813d04ea053c59542758402098c3b48216829f0274052845d0cc201cc0a794890b4619e422f82b70c721a1c28a8aa3266a0c720a7c257004e050c17e404fa4d200e411585e30d5606fc25d814f04ea0cb4163948d08fe51840a9804e865b3c6c93086070c1e256a163c66124c25234307899d058d09d62f084bb046221fa0a7cfb5007208ac2f185e10d5606fc2d182750712498493286070c1a183c31c8aa305fa0acc14a8515266a085c18e84790402053a13ad0d9045612ec2d1867904ea114c196812d02010cb611580390bc20b561968f5709863d5213ac0390bc60564a8793150e2906fe25181be8457483c01c41bf807212ec0df9427071249a417d82c304f205fc7a88fd524e60bac7f28c7f1705) (ReplayFast.packedGroup 6 0x21b41de41fb840618140d887c517521d8c0fd82550c2a1a6c32b82e704e209ec433922284f70544387827a849b0d4c12689e284f7150c13ad00713ba00c4178817b82f62a82138c20304aa1f140fd87630c2a0b9c32c84610d3609c4aca85b084e309543e281fb0d36245a12bc8670591095610187c50362181412a86a0849b15244ee824d09a229a46048a0b182109565aa86ba849b537c0bd41fb83f6497209ac13512d108fe145829304b251ba115c925126625bc5ee40138cf6004a108c21122c1025604a8ee8843b166410e42118832264a0b5cef51cc205ac7b4420b953a0cbc1b884da83ff113c57841f5859645040f5821683e31abc5dd41e98a3e0d2428c400b8cfa002a0f3cb07059d027e2d4809e83bf1a041ee41cd8c32124a05fc67b017d06c633f8bd2810f0804043419b8b121882022c04502b1062e33b8bbc82f304d42a04171828e009a07ac1f101ea136a018c17900623bcc683817327663cb2096c17902a23cb40188ef302e204b20bcc6cd006300c47b3866b02d2404c79687ef0c9d04b696d8e5e806305e401884db02f200c481390230986226a018c031205605e481384191d5a04b48158179204e364c20b901b06e2491c093412d82f2409c81584191d5a04b46c9828d07be436420b81270d96406c18a82bd036105e68158179025a5164756841f29d2406a0bcc17909aa408c25d812d0852116421b901d06ae0efc7f080510086032c0c580d5031e1f4c0f98fa7205a172c28683db247a0d0a0c5d02b2a96379a0bcc1791b2602ec07282311fc105e60bc811520264cc47f04179825a04640698f2d003651a41444127a8b21b2c07d90d8818b120c2478c6e80af07a402b409b9dde05dc72c409582ee3922049c09302ea05cc70340939c2e05dc762407b8b3e0bda026c23b17fd00ee2d585ad184500ce2d4938a801b0bc4391921921090006000800d09e600cc00c895e806711a445b402f850609fa006c02f0066000400c815916fe04945c28b830a56003201ac0990d7100be019802f149900ce279863700661634525403380323b8a017c159000312b401780191cba120c1fd8e0300020984904813f1da200cc61140019c0618d472e848307f60c9c000802f009a108421282030032163c1c18675006a14ac331803b00f61e8cab88e970b3209c43288cb6806b00646118e030c6a39742418001005e01344278979006901ee31a84e50fe61c0c345824d16350136101801909060c9c2c7838307f6148431a84e50cea1dcc3b687710f461d6cab887810fe23a5c74f85690b323b440cc8093027e085490482670496185413086d321aa146402685230ca62c5a026c503196100be72e8e03003200bc5c280011142229401a4033864e18d43c387850f121e8c3b887f51d2e1094139868a805f0004701863508d2013427a80330fd600bc00c8bdd1ab20bbc344402f80661fac3b687570002013427b8e03033613d4017824f0c6a0e0c04d83fb09063a7c0c5812708420e8c062827306ce05e436486d7281e025403d91d482f300644c0404d8066380c3ce8e970099026e24382ef0d150136026807980322f72026c24f05de09ea019ce031ae611a400c8bdd0b1a3564019403589060c9c2c783830c6a0bc4344809b0fe61fc43d1875b0ee23a5c1d494a7024e066c03c8365018a466a000c001006a380c00c804d17b904362428032809b00344eb4001895219d4701803507f60a0424181cd0c6a0e0c02680c5021a1e743c08ed10f4a1dd409380790efe1f0c3d38745088e0f2c42a81df18fe1374a0786d50dae432c0bc83630b0e13943e583090b9208fc36386c9000207fa0efc3fb0502120c0e686350706013406283d506c604343ce87811da21e943ba812700f2115c3bd86d7012900d60f381df1c0618d401a8bdd090a16340fa82f117b61a243f888150f1a17fc39141f59c062f74242858d03ea106c1ac41f591662f6a01ac4bb006a2f5a0f3c1df092e2f020efce03021a0a043ce87811da2120c1fd81cd070618d402684c306c60314a0786df0ed612b41ed412787f6120c193818b024e10820eec1c3032d072e17f90d0838f0edc5a441bf892e1284599400b88061c4c0054125824a064e0df80d9136626fc0e389c103261a5c04c924503962c9c4d789b10f9a2acc4de41cb937e03644d9844b14ae070474889b8838f26fc06c89b3089606fc0728647257a523434689af13722adc4de41bf837e270c4df898701b226cc9c987dd0d82071c4de9337167227020e3c9bf01b226cc9c987db037e02644e185bf038e491459341c7937e03644d981bf0132071c4da84010cea270c4c384e70c06266c32d86a0838f06fc4e189bf130e03644d98647160e270433883f90132112c9c9924507b21f6c59389bd09ce08f4301865b133506fe06c84b51365036606c8019138106d620c827c81b30364092c9b7094226c206cc9bf036a03644de872b0a4214ac4d889b9095626d409286fe836b270c4d88099137e03644de8625248a2c9c0da8a8d090a159c4da41b5937e191406c89bd0b121fcc3d78793050d036606c89b7021e064e4d884b713850496340928f0661036606c84971369036606c89c30d0204944df916529e226ba092c4030cf626fc3f887f70f1a1d1478e899b01f610e484840d9893e26c2043c1c30d09010617e8f70807b)) (q (ReplayFast.packedGroup 6 0x1f4a178561213109ce03e942f09bd09c6330845484d30bb431286770aa642a499542678a4214ac947809e84af0294161873904ad079651f84ad1485002e32c95290015018e12e8e51034e018c0f28616831b16bc0c6425582521ce42d280a5051a093601e844084670f3c5d9422d9512280ca708b5a843729b44f394e1167d084e0a881a283c3019c08341d98d96056c06681691c2a05bc787416982ea05a471041cb82e605d470641a384b616ca0b8c0cd23fa05c20cbc6270c920ce20a7c6a9053904ae21a80fa820b171421940e79812216c53440af958e2ec204fc12b032e2bfc0a780af013e2c2c08283c515cd02be0738af3015e027c585810515ce043c24b8afe81cf065c57f8681020a2b9c04f8b0b029e100c2df86590d22445431f84550766039a0cbc10515ce027c585810f015f02bc588414f89462c42082c49d15fe04ac586809f161602bc58886af0b7e191c312844b09522bcc35086a70c2649245658591091e1a0c3f88dab146a483417b409f820a2bfc0578099161a053c58780af162217149228b090a86149c0cb803105da2ae490689a715e6121404f41978586401a0a7cb0d020a2bfc0578b110b8a1ab436c8c871612150c1618527200d0416082812b80322c3a082c0af162202b425d85c505b903a601184de818f1ae401840af896e2b62046c04707823082034c05b00d2222444d406989c2016e05780c7011a016c03484df0465031e057825b018e0f9c1f98213029e0b9c453822d1841031e06e935d216e03a2057c0af00b6031c38794592236569a063c08d018e016c1af40c7818e096c1f483e7041a023417140c7811a016c0578069046502be2ee808d01ca1364082408da41a023432d825b015e1a6c94380c702a216ca063c08d015e1a6c2f386af002e039453e80691136462c0ec95ad0e5102be90594b500b6023432d80af018e005c0728a7d00d2137c10d40c7811a196c12d85b302a2482a046c67f01ca096c22f80c7081244dcac8808d0bba11c400940c780b6039400b867f04b6117c2df831b0c15016e12d80e5018e15ac32c807f0b7e016ca6e825b01ca182c02c81a70b763942063c0c702fa096c10182e7025601a433f80fb0072065c0d181ca832f08249ae80b8807319fc07d825b05ce434401c81970397051c03940c78cfe080c2c1825b05ce434407281cb07c60bfc07d8525018d072e2ee80e50209053e0a881d503d60a3a095c20300ce01bc12d80e50cfe4344173812b03960bfc106866100721c3c0a7815509da18120e5c25b00de019c0958255039504ae12d82e721a253b4095870e820b1a5435a40e9820a1c3a034c25b00d20a3c09e829303d60e62034c1370732096c09b824d00d2165445381f3184101a609b837700d2099c231406984b60b9c33f90d101d205440f08069026e09341bb82ff041a095423284d3122d099e087846684ab083460241e183ca0784031424d84260f4a10dd18b1201084e0f784fc841b0af415f804683fb4a3c1f0926e83db3adc1398f9483630f0c1df8e62835f39240ba8f22833b3b5c51641919c3605dc764417b8b4a0e2a0bcc1771ccd0276101817b05ce482c0bc82a102f6080c173826904c249c404e818f9dda05cc794409d813a543c0c2c01902db26a435d40b789ae4cea04ec17b04060b9c13480b704c2064438686152b2202742ba80d58d420d7a04ec0d5135a06440b8817b04ce080c1738269013a51a405b816d0be2482cac882610c2a0064897819d0e1a06c4013861f23b247cc0c7851d035e0d7c011824c81ab05c406a817b2416080c173959104c2055c00c912f033a02dc0d8818509b61c541d8837107e506c60c0918b200902de0bd920b04060b9c130819d02e244bc00c80d5016e01bc09d81812b22462c44d83ed179d02de101817b05ce098413481912416099c0b8809d004e44bc00c81570c3e03540c284d709b202dc0d88335035e0cac1f941b1863a2dec4d440b7833a07b405b8714832305ec905820305ce09840ce817104ce09a404e8027003205e433f8317041a1ec40c8869d0d65067609c87de832344bc0b880d5040605ec173826102f219fc1338269013a009c18b820d0f624334307920b0622084c00c819128ce4f1ca3084db00da0d1c13a419186de144c793417b82a605c20bcc17902e105b60f6816c82f3054c172417182f20644387820302e2185417381fb0c0a06c4359817a80ab03ac02a8bb4832306440fd82030c0a06c40bc821b175208543598ea5200a107c19a8ff0832307ec101860503621acc0bc81710c2a0b9c0bdc151122d05c60bc81fb042a080c30281b10f8a2ea40b8817b052a06742a1827082f7142c10a81a7241609540fd82030c0a06c40fe4171840618143e28ba9042a19fc290817b033a145c14a819101ca482c28580f9063205c20bdc25503f6080c30281b11752085413d817b2416069c28581fd820a05440a3807308fe1acc0fe427b83f606c41018605175206544ee4255840618145d482150f8a05e43878295033a150c0fd81b104aa09c6359900684ab08545d487c5040618140bc870f052a06740fd81b113ba05ec0cac2f10d6600c20bcc1fb040618140d886b3175208540ca82e705c2219c10d867f04aa05e409c82cb0a0208540d381fb0296051c039835e82f305e40b14255854e51bc91182c909be) (q (ReplayFast.packedGroup 6 0x196c11e842680eb4d1c0c7406d80da086499d84d709aa05441da812d113a028c25a807905da482c597406da676135426b8133031a041ca2c8219004203b4036846305960dec0a180d506be491403a8a9b0c0e519c10a821d086503561bd8021043215dc20e8433042a519c30380d4831b2c4c10f40ff869e00c2061c3631782123c172405580aa0d8203bc4b3070d00560bb801480a727345ae8125169e0ae42c494f1165e140c4ef848f0fe62dcc3ad879316820aec1bf84c9074e14845e48b2f0572140c3f98793099214dc5b387f10ee21fac24785890c4a19c445088a500a617f42fd842108461ccc19180ff03f2030a029c2b90b122cbc28187f30f2606343f8878d0ec21d6c24788310b5e228445286ed0a6a14dc3c18b410576014c1bf8b6709f20e9c3aa832101860d0403b83c8827b0dec09e80468583087c16081a7266a0a4c742847684370074010833a8033006410d422d803208b210bc019042d065600c8194872300648c1419d8032067201dc0190075031600c80c484a70064129402f803200ba060c01901810e0600c83ac86f3006430d43778032177a1bac01923bd0d8600c836086df0064374436b803225121b3c019139d0d8e00c86e2837300640dc40078032001a115c01904550d6e00c8a0886b3006440f4357803229ba1a9c01923150d3e00c86b486930064653434780322bea1a1c01915dd0cf600c8a02867300644fa433580322cfa198c01917d50cb600c8a6c86570064651431d8032307a18dc019189d0c6600c8b80862f0064647431380323172188c01918f10c3e00c8b5a861700646174309803231ba17cc01915510ba600c8b0485cf006454a42e58032325a171c01914510b8600c8cb885bf00645df42dd8032300a169c01914190b3e00c8c14859300644f342c7803228b215fc019188d0af600c8c52857300645c242b78032312a15ac01918350aae00c8a24854f006461142a1803232da14ec01917f10a5600c8c7c851f006463a428b80322ac2143c0191511098e00c8b94846700645d941e58032296a0eec01918cd071600c8a16829f00645b84127803218fa061c0c32335037606e81272062106475741278836105c75a40dd968e40f206cc0cd0ea1024606687ef0f890236099815722ae1812043c263010d00ae046802b16aa491432c94ff03020a1a046cb5500564454087808d086603640ab87c4811b2d5417b8659248a00ac26d8f9d054a0aac06e92db222a15d42bb8569021e19ec1f78091038a023420281268123054c02b87c4811b06040e2815721b202445ea808d029d0716052816081b32d5426d8371038900ae00c810f00562d542b384d525b60364438828b03470bb401840d996aa4b6ca7f80d902ae068c16181531cae05d479440d996aa4454087809d00af036c007402b80ae2d542b384d525b644542ba810f03060364007923f02a60064015828f03ba08cc5fc41dd8032120c8b840d980322d54087856700863ec42ef405796aa135488a8575247e0a545aa856708b2135488a857703ba0bdc17882ed01b208ec021805100ae1d2c0f241dd8ace196433d94ff03ba50bc0a8815305be19bc2d9889d05861dbc30041dd85ce183c30f825b0e0a0774300848f20090a565aa8030851f3cd40ba8e7c851700645be8b5716761214258428980320c3a143c2e909b50a0e35386a50aea3592140c4a1145d08be242883083ff196c11e416da2364b6c2714115803208ba070c0190012068422180c108061984a78867d02da038421d843f28c6049c12840e1a0f616042b6821f0042068422d84592aca045426b84d302c6033422780e0822b116422d907b0aea04540ff416d8032068422180c102da00c208ac019001241eca94827101ea18fc27f8115069509fe0a3920884fb127424b8c2c84f7128c5ed4275910621f20d8c1b11cca0f1c81a42738b7a011c29e81fe80bb0394926805d241508be2e2816c842302ec1179558806719140194137826e52ea0b2ceed1eba059479441dd9e5211b480241c5842245845969050822b0e4c2c0860f0012116c10481c529ce104408a81dd004d03d627084db0bde2edc09d80f48067149c0194271a1a608be07b8270842f1b745fc84af1845076e1c185050ab90686088800882d7184c92440f78c3e098c07b82f8801f4a6c007400982d60024221907b18ae434c8f3827304fe135417d84f082d7002426c84d32a5209f413a90d316aa110c17d94f10d6229bc90b84b708a226ac2478fe6801300240b584dd285e434a0b5c07d21a50026004816b16aa0e2417d416b8ace110c17d408f819e4ecc54c4009801241ec8699529011e4ecc0a8816b034216042b6842b0136076c97a840f05c203020edc45907e506868698151276641ec2b68443043e24b404d80c1081e135c349416ba4460b0c0f583f480131374a78867d20f60e04270856d0aea297c004844314de000c480822f02d612dc1cd84508013068404c86b1146e068426880090ded068614081db09c22d5400c8b7881c3085c07081a1008d076e13d907b0ada54a48698149088617140a8828309ae00c434980c103b616ca141c42f04fe103c359428184f61714a78828103061354866843c850341ec8f3827b2a52047c13e427faa52100c5c5843d292a136a13ec403171610f4a4a84dc84f7171413ad4f121a6) (ReplayFast.packedGroup 6 0xbf439c828d10ce3fa2009c2ed000606345c184d10c5e004c44d801783420ac2009c48b093624d400b81111579000e0258091031a061c176819901ae017c246800302220f12001c6590b3216fc33d80e50826000c2bc8717080e101408083af011a004c0af80850729000e33d82f70006042405f8b908097063404881870b3216fc052803d0096132c1e2419981ae226a0c3c0d703be226a0bdc0a5007a087a048c0d701220bb45b181c70122035c1768b63031a125c0058b568097101c02581cc81af05ec17680910b7e2cec37b84ad16ad02460c682ed01ae017c04883cb030e09045aa89490046136a0c3c2ed01ae017c04883cb030e49940df4187a4ca1eaa06bc62f012206341768125079e16bc11d848f220a14849478b3713be2cf2048c62f05da073c02f818d0b12049411d87950f861f043bf86c1269a2a342428091014a16941038043030e1f3c5aa8199077636345af40918b4a029401e82070b8a10cc968838b26720a3406b821f048225240f18aad166602445a141cf8b120bb409287950f6e1f020c6c2ed05e228fc256818c8397399c0ba8f2e8323072c0c840ef9eca03344c2406181de01820d1c48504d903be07781a2802f005c5a582ed0635068e00b8b4b03460c6a0cbcb55065103be5aa82d909422fa200bc017071209f2073c14b1e35005e16c801700c30ac462840178636003c5aa82f5039e005c13b82c305e2391c3f792db122d005e0078077039e0bd457689f3071230b418d825b00c2005caa08887188a028c0dd84871c75024659387cd16b1003e5aa846f001e16fc183890901ce1ea490392db157d003e0cb800f16aa11bc04880ee832f2d54007816d090a410a0b6c4ad0569016e0a987c4801f2d54a2a8b5508de008c0b680e70d46065c02d818302a6003c3e240e796aa11bc02d81970c2a05442d9858481232d54141407780ee02040118b5503f2137a040cb5511b24454237802b012207c203bc1d10ce22d541c484bb00ee236488a846f03e228dc2d385c1088e134431782390102173460881bb07f614445dc80e6810315dc2b48a37015612b463581bb01020a6c7d24077871201dc077c699185501de1c4807709522f9a030cb550b824b0c01983890cf60394285951d081a07a407791f300c107463b1803316aa0744351857721a216120e8cb5503a2137c0e88b5503f3001404e875909b507c65aa802b09bd07465aa81d1222a00ac048c14321ca02442a341d18046022e0e882b68067196432d803316aa07c426f914709c2022c1f241f183e24ecc32d865925ba00cc5aa8213058607e40bb8e5683f30b0c77641f18c2a48220e8c4b30569065e1ae8120831f084c943405b82424b744b940339136127430a80330d364972019c18f00660b6432d865915ca195c61a82f30d3e27b40cb81bb186e182c0e88fa50586565485b8068806719ec32c865716aa07e434f80330b32182c001907703e20ce44ec83ff042a0bc402d898883e3196432d8b5503f219ec34f865700661664001860b20ee074410e837d03e2091410c421d9c7a05dc7d293a51dbd086610c80ab1cae0b0c911806884332f940dd8ad483e32d5432d86570cb2190402181f115e2028c2908219044e08941108ce119ba08741a181bb057d08762c886d10f5a1e3410e91cf112a311210ecaed0c4a199a10ccd4b1c7a3eac6a3822304520f1c1988be50b221ed20e8c8d1216a0ff2019c6590cae196c5aa821d043207441a18ae915d618942c4823b006507460cb8be7188602ac0dd81d0832f17e40cb82bf187e537c42d8a74843b196432b8b55067227bc4f989f10c4a008c2c4803309be08d404e421986362bb4268821929be09da0e8c0811f4a074472b41f996aa196c17941cf93e602ac5f4418f8cb6195c32c81f90cb60b0c32c818f0686195c15f84bb0c2a05fc13894610672073c92e81bb0d363e920c7c21d0cb208540ac818f014509c67ae869b1ea1085630a821524b9087632d86570cb207e210ac69b006107e612d81f91df6125c57141f9910e05fc25d8215057e0ce40dd81f928c248ec911836b1f3d085610a80a3249a1a7c0224219988a27cc268885b029a310210ac48d110e05fc25d82150c4a45943f887f70f1a1d14a6984a112d6148411a89d9043207e4a3092231f41086619f81bb188616fc305805b16f507e60fc8f40842b221c0bf849d15da31144f9920b249a06ec10981f98d363d120efc2ed09421274598418f85e20bb413b862522ca1fc43c6818f031a1244520418f8942063c24b849d14e1063e13b814b25aa29e485f8a2e831b077c521405f80be2cbc0c7818d01c203aa02fc05f014612cc58e405f80be063e59084ad1639017e0c78b2900be41ea0c7c659047a063659184a11639017e2e2818d030a171457e838d00be15d488a8023113641a45d6906c831b15d40bdcb550d4e2d44350415784e20022099c357052a01d40d18b5c80eb04cc5458157140a01d463b823b10b604a401a80430866092487780df02f62ed419b889c80eb04cc545825b052a016c42d920b02861664634835700ea07540a98199034e110431d8bb482af04cc0be8a8a82670a5417880ff025b026401840ed81da10b478240ed885a10c482e4075806201a41768b5c80db01b40c190a480db055c0a8933b00da135c19494590266118c03a80d58046)))) (q (q (ReplayFast.packedGroup 6 0x226c25780e1009d04360a0810d05de093c2ab855505b61cd451c414d91362d54015800f00ee03ec17b41358a8e481c1f240fb81f6481c2a382a51eba05bc72b40fb87ca0a940b340ed812200c2045c08b02da0a3a045c08b01da002418b84a1056903b607682a10dee0b34045811105f2079c15581b3062d03b604584a301c20c5a067c6430c9a0182048c0910fde02a2048c4f1019e02a40488151125e3adc0a98de92086000c07d800f07e603b409a839f074240ec1b89032826b01e4080c4af046503b68218aa501d903ee05480db216e3fa2067c0cf043d03b620c903e819f05440488025804a086a048cfe9026a02a47f4809127fa0142048c0a9019e542404840cf819e03040018287208603b423e82e681db000c060800f042d033e9c382f28153000c067800f042e1fb406080a903420a9c06fc4b30579033e7f486db1ee242dc5bb80cf1cd640ec7f486db1ee2015481f800309860f0c16e40d580064b5a04ec3d507a2098a036c0df180100ae015800e80ab49cc0c180d509ae135409d809d03ae07bc22c837300da450411f81a7041e087c1da889d00a9027607d927309ae00c404e80d509aa03b4a3685f1018200bc02188c7095e0ddc1768b5681db03ec939818301aa135c26a813b02020fcc3e981f3134a394446380ed043e0e72080c07108b20dec55382c1118e0e72076c13b24e6060c0fe933309ae135422c81a1041a03b207dc09d01aa0bf204ec0d524e6027406d81d708b24ff4905814b06bd0356939800f005601b433d84d701aa07bc0f594ad0d42181c30a861305261c1206ad273001e00ac03683f327fa4d1c11f81a7043e0352009c721002503e61ba82a681db003c0c788c72086094c242834c81af1bf412140858cbe145a03ac2e100060214161800507122f6c03a84871fb9021604283890265021613082e12412001409f8084817f000c01840a986ea068410b409183da00c2046cb5502d61a8202cd0d714be0db2022c5810042009473d84ff0619009e2ba85810cc2111421f845923ca221427d401782f23be2009cc4d09663072001c04500b2009c0018017000a004c178808d1462180453085b70f7e448a046c0030026005c317825b04fe016403182f1000a18f4013808d00e6142c32e8091091e448425b8bf2812312dc5c4408d8026042c0134059804e1a5c001801304c209fc02c803986be080c33f80fb0072069c039405985e2004c00b8003000a011401382770c02262c3df8906808b12bc013c003004e1d8c00b80051e3604fc00980750aba3972013c02706ae004c001802700ea005c00280452416216c242862f027e084c034819b0d061fc43c684df088e18cc02c80858aba2f6a02cd0bf04ce17d2022c2f104f1009e00b8003006608f403b4017804e004c1a982f10026009c00b804500b22954529849514b901660018013002e0d3c33f825b2416493444d827f00b24012022c0030026005c1a780452416226c246900504b609fc926867f00b321e402c821323f1016607284ef0546131a022c017004e004c17880850e0e0bc413b862522c61fac83e80130006125c03a86431272262a00bc003002e1d8c013801305e20114904824b00b218040488a3080b30bc4013805905e209dc3128013004e0214001876322c61fc4046828101230bc4001876304ee18940098027010a458c3f887d9011b1e343928a33131a192414c94d3036e06ec2908aad151d011600b813f008a0fec17882770c4a009c2a68059892e2952022c00305e2005c13b8763004e004c3008a7f146230ec8b2401780061d8c0a18033004e004c12d850b24164934031827f00e604fc2ce805906a6226c1998016804f000c046825b040616940a1804521d609fc8968575035a069c01380910066176c28583152769024610190eb035a01142ba912d069e05f438b915700d2092406f923e811b0564001408586b6121c2468a7e80a7091c814404b920205c439b4023a682027200bc00310b600cc28583f70ec6004c58192cf081a012c00b8a37013e008c31680ed15c6153405140178026127400b855d0145012e02280a515e9005e6148c2b13d6053461340138712000e00b80130006226c4708291002f004c0018017009604cc25b88ea809712b42578ae0802f0bb40c680030026014c00b8091011a017c0258084811b04a438b80a5051a30944a3404b8a061fac83e87f10ee21fcc3ad804b011a04ca048c1290e2e060c1f981fd05fa410c0c284d9016640e4733835f07860d145a08b3d166e4bb4593401781ca005c052873904ae219c12a8037020615f40b080f90cc20d7a046c5910c5e0fec0ed405380a60232014c2070b4a029401480a8811b000c17e8fe8810b2d642578b8280a70634354800305da0614029801705fa3f9a029c599014a0f8c1264017891e017a009c00305da004c5c18013031a005c00984a305b1004e00982ed00a6122c247889b15a6017a029c00300a6004c0c682ed01222dcc92887f10f1a02340cf8c63158204440424091a51e081c290853900be2c9c2c881c10c8a1bb45a781a118fd014e00982ed05222b4c02f85030fd641f4025c9070325004e17686f70b12004c31282ed0006063402586830fe21fac3c6907d2796023463f939300a502360d08085a7262d3a025c18505da000c0c6848b091e226c02f80a524ca) (q (ReplayFast.packedGroup 6 0x18404482d9129222e403d84ad13ca18bc086855b04ee09045c94089892e1af2030c00700c22d64144807b8c5e1954500406189520182035c34f022a002a00fc013003d018e247848306f1007e5aa806305ee003a005c0ef00162d54046810f03e2007c26f8a59032e451ca94820b09c247ec09b8142803f03bc00586650c26185430381f1021e4b740cb81510b660e24007867b01821c147738177011e391a005c00b01de01ac00f807b01b2034c0de80890c120ab407184030ad61c4c093886b01f9038e077806b00f6036406980890c120ab432d93b1003e226c005867b03d20d4407187270ade183423a40e382fe038c2248e2d02ea3c4a044c00b01a6018c03d889b0cf6022443f40d380d601ec44d800b01f212e416180d305aa446c0b440f981de01ac03d80d92762226c00580f90c124bfc08d872705a903e6035807b1136002c33d80f903da483404482c305a903e607782f701b31a442a28097079a09ba044d1e7265e02240dd40d39e4a1314787407b80d6002c23a84772762434c20583932756226ca348191175a01ec76381771c3101ee0b981751c1501ae035946100f608c409c9319058101ee035814b028a052403d81512a52226c005842b01822f4203dc0ef26ba01eca9483ae80f70634393406b80f601ac44d800b10fe446c18f890109160daa03dc06b1136002c07880d3258e01bc033952910fe0fb41d781e680d7002c077867b0d22100c2178a3d01e201ec0358067213223042cf812703ae281a03dc0ef0d22002c2178403147a226c33d892301b2052c845807a81b30e344ca887e80171174a23800b027a5314098813b1f1625d48f186088017117420180ef0cb2511c33d80f9031a49cc0958147071e297c64481c902961bac0a2800b02aa2b7c06c81270421051e83d845c8257434c22e40f988ba100c2c0847281b303640b140df8006403a05dc0f906ea037a031c65b02c9017609880e5025602ec157856e8073479c0df4015802a381c0b78ed280670ab4108886b024d004e019920b040600e400394dd0102084c031805d0025050e48081ff123900e6019820321a20bfc019920d2416051c01c403382e20354019819902b2050c24b84ad05b9050e06a820329ba0b0c0b88053028602cc0018e4702de05dc7a792711dcd056606a820329ba0b0c1c4815911360d4c7ee8003071205ae250829c81ab039c0ca852f01aa039c10b40d5832a190c07380d50a061fac83e8fcf12722db206ac62901ce05640ca864302e212bc0b58a53139254cc49c85b906061ffc3fe8669046a1c6c360817d036a03520cac12d02b206741728195069e47e40b880810406401409c81f4833b04b40ac807907120a54241812d040605c402980b30132067473e4195871208aa096c04f000604b20b8c007043206540ac838902e204041c48171043a12bc0e7421d871208749e588010f262d9c257829c843b12bc1884171800e3c6c08a82c70476010c0b891fd2282067472b421984360e2410c421b822a02fa10cc007051608562578286841f052c17e412b81ca04ac05d420d82ba03c411b400b801603020f6c033000e0592008c081002207b2104c027024d07fe20f86e483f7000c37f402d849e18c4001802c83f3366ca4041f38d520952003c5c5000d01a62e29340802701a4009405380a6004a0f8c1ff0025015e2e2805683df1714a0241ed84e6004a07ac0f50025079e20a8012818f171406341958b8a06520f1cff500250046008801283bf1eec00940358b8a00d20edcad30025075e260801283a30d2c00941cf8b8a0dda0e6c47b002507265bd8012838f0ee400941c196d6004a0dfc5ef002506ee2c18012837317140dc41b7889e004a0d9caa7002506b60e48012833f0d14009419b8b8a43320ccc23d0025064e4a58012821f043c009418f858a004a0c6c50f0025061e9d68012830b0824009417daa1e004a0bcd4af002505c62e292d082cb44dc00941238a72004a08bc5e3002504262ec801281df16fc00940ab8b7a004a040c599002501fe123801280ef179c009407387c6004a026c3e90025012e1228012804717a40094007800e4b441c4804d00e60bd403b93410286045c3f7804b00460b4a025c0030ea1008e24b833c800f0e24026807700fe001c02581fb004603ba025c073009a01dc03f80070ec60204011804b021253b47ac4081809a01dc03f8007060201dc0fd8023019a3d2c0b78e4280ff06143b1807702b2050c89780730fde096c2ce93410a8d01ce026924d0fda01fc0398497131501fe0078b1880e7004c0bf84970f320cf2026c18500e6013403b817080e701dc44d404d84b601dc026812324161184aa080230a8d0136040876300660134072850b04b601fc0a3806300e501363b18013058605c402681790156395c05980b5240e019c00d811702c905e616e94df14c5013696d93411cae010c055804c82e31d8c161801302e245749a080431ff6056444841718ec60b0c0bf8f5c82db05f40ac416b8c0208ca0b0cd59072103de07b81bc82bf2d546b5414d80064caa09ec1f3027903f63308480811719dc07e404f800603fa009c0130946022c00183590061004e0a6804f0025053644d8b55017e022a027c89b01160534001804f02be0684a788aab17ae18443f590a308862dfc9c782d682bf013c0a68c30809f) (ReplayFast.packedGroup 6 0xea015c007005501460038074809f001c0994049800e085a022c00702c1000600380008087001c1af4041800e305a01fc00705fd00e600382fc806f001c5154035800e2e0a019c00718f500c60038bfa804f001c1534025800e0a52010c00716e500760038c0e8033017400c801d21a6001c13a401d800e052c0a880ff043e00940604019800e01741a7801d09e2083c003834f003a151c02e889b276200643938131099d0066003805d069e226c013806d276200742a384f1000a008423c856d0aea006426783ed00e24bec0b34019800e53146448018804f001c1a7801d0a8e001401381310366119a013c007069e02e2010c67d0c1a184c201856e803b001c02e834f000a1fbc01c801d08f2100c13a401d913647eca5a8c00801f001c007400b8d960832002c01d0016001400184a300121bfc16c401d8016001425780030dfe1132005c005001612dc251801d01c20b7200ec697042d002e002800b0d2e035408a80310182042a005c00b0042045400e4021800a1a5c007401d825200c405480ed13f207bc06d81208017007401080050d2e004c17d8035004600cc2c384e5001620042d58673004e1e8408a803101da0b44798401d800a1a5c00982fb006a00240028697074a0072010c02100260c6201ac035095e001201ac03500420c4201ac5a502f500ce0198521251e00841954033800a002c4008793004200cc11d82e280175344251800b05d100ce00285ab0d2e173c2a785570b16161c1e58023040e49940b6814f013e07740a083f0804300149e587ff0f1a008431482848043001408a80310a764f2c400870b00261a5c290928f00420bf40e288cd01523fa404880a7020a0144137402f873e008a002c007043600cc01b8035079600bc022800524ca00a2019c037005e00fc01180330012096c099920b10b604fc0ea85e5069100fe01b803507960e5c002836724ca00fa01bc2e5006a0f441534035806a00dc00982e502fe0b1c020823b00d2010a01bc03706ce001401b802b01c204cc0178023006605842c58383254204fc76887870eb60e8c193885b069100de01b8045802600ca01bc02f0056198407080e5000a00dc12a85090206099201fc023005e00d400281f3025200a402a8048805f001c009802f007e2d042568009026500be022802f0c5e19544cc402f808a1624009802f0c62093c91781410266002401f404580260ae414594e1058d00fe009802f018d00de38b8129006d00ee15e8499054d00ce011803307aa12ec00383a528f2030c8364033800e00ec00382e50572008c2c5803301c20a5486587870f16454c0fb82c68067001c05d402b80120d82013c37f07060a72011c0270046001c03c4027800e04b4011c0130d2e0bf4015802700be008c0018325095e12d4051866101c227245d885d11032190c0fd82690bd6294c125818f03f100ae2518c54804f008c34b804f001212bc057402380461a5c009836e803b51e400e903a80471a5c01182df0056009c13d402b80460b7c34b80e7092a08ca013c02703ca156402f40278202008c16f811101e5008e07580e1020100860a7853b0571007e2bf8205040200fa00ec09d037100661a78022802b0e24060400f80260bf2004c67d001e087c0c181812a52007401080150712009c00f80090342100c330835520f6434c06081070032049c2b68045039a016428381a507e611641284027802a076a00fc00f043e005400f825d0102069c325803c803f003c10f802127560e2400f801d28d2030417e809a802b0e2400f802705fa003c02a8115043e0074a3480210302005493893ab219e03dc159845903860fca013c00f022a087c00e9469004206040c184db004e00549d590cf29e2066c9d0402785fa007e007821f07122d540cb815f02a600c401e80c0802b39ac0bb8efc801f003c08a80148033055c83d821f08060824004400f802a003c83d858102ae54a410f80090806049c01381130032137422c8087008e06a40db80a103bd006600484d303a1005600784df20f6087c0048157024e100c01384e123ce434c01080f70cfa00cc278400f801e087c00e8019265e0054304814b003e137c5aa82fc803f087c00e8019265e003c08f401989c22d5410f801d001e02d4304820f0029003e007821f0042556426f8b5529dd003ea2c821f0042046408e9559025e007403380b100de54a4007808324920cbc06e400f8fda217c12f80c10f8d002e25784b5068e00241a1400780c2002c00f8007001e2d5417b865b00d6060c02b8019025200ac4fc84bd0249015e00f81970cca054c02b805a80d7007c5aa80e9003e003c003808f05ed006600f8007045a12b400c406180c2002e005805d91360174069816a80bb226c001817f0c561fdc3a283048017002c03580ad113500ae015805d00f612b4254833080f7017414e802b09660c2a02ec05d011201865aa80be80bb01844148625011900ae030867b00f6050406c8b55001e252401584df0b8204d4223805d0c52022c2c49233095a08bc533408b895a0b3c19683fb0115036603d80d3892e226a03dc00700f60de414e808f09420c4a047cb55001e00ac07d407b80c218a403d808d8caa276a03dc06100f60226250889a80f719ec5aa800f129200ac2e084df026a017403d898b13fa0bbc4d0407b8c521952030c0070512))) (q (ReplayFast.packedGroup 5 0xc72001c003004e0c3a007c8190621003600c80050016003400b82a5001e0aa400d911b00ca04bc0c281eb03a60a5c7df8fa91f26399c0c480bd01ad006e0028017001e09ac006812f059607ac00081c103be001400e8017001e09ac006812f059607ac00582a50552000414b80cd00ca3efc82090391cce3ea47c9836501960624380876b07860f6a00bc01300723f9a007c00d002e001400c81830102004c00780b3004a001400c8d970212002422981ca802f005c00c800509ba01dc26f4017800a00640068017026211640db4017801a04c4963945902b9003600b800d04d6033496d80b50166056c00d81e0802f481c006c00f002d002e01f800b04d60b0c0068021035d00360068005001609ac1618001019a071c7f38fe3005e376a006c26b00161fbc00c82c3005a09bc049800d1fd100b616180218032025403e942f09b900360c180b703961b2cace8e988017003413582c30042004c005402b8006007a005c0050032002402691fb0016569a010d3b300fa129c0028019001201cc011848f0091003601f801904d60b0c00684d91fd1003613582c303b2025a000c01904d600ac0708001001a001c0288033006a068c01b400d8032000401580e10a5d000601580010032038402440018a4200043218875005a1f6c83e893900260492000c019000a00ac070826b009e00340108123095a0002010c645095a0102006c019000a00ac070804f00061484006872300461f7403986c1029a4b5c8e48013247e02942a8846b01ea062c08b8020805700640048042804306b40104029890e013a013c0c105d60a1a012c0392085007e00980070076001c0088215000e15641444011800a004400380250622190c009837904b204a438b818f03ba009c87d88010ffe1e8c3c693930616007c023819f061223c40144027800e16dc14e401f800a007c0294025802212bc0034011802600e400880de800f009401380071135009e0158025804a038400c4025804a12b4013401d89760062000c0310002007201dc4af061d004600c803b0026004401480630e2e00ec00280110052004c0318259031e0e0401e80c50252123c04c818509060c44321804512720cf2022c0ab0ffe37dc3c68521272605e4185819f036d00f6008803b000a00a42478099031e0e042418965062100a600280810046029410381e300e600a4659803d278a110426b80f1087a042c04c4011800a004401182070325004602a8181000a060c008803b018a00ec24783970026120c0318045062209644b2838103fa480a02ac03b0052008c002801300c61c5c094818509c100a600980288077002400c4007800e) (q (ReplayFast.packedGroup 3 0x4c47186f10039002e00280190002001c039923f0392012c03f80810aea15f406880090036007c00680a5076a004c0c0803906d206c400584851665002e00280190016001c039923f0aea00040e4807f009602941da818106d2021400780090036007c318824f095e06ac14f400f8032003400480070036008400f4007803200240068023001e00a4003400f8032008c004800d004a093c00784870b22032489a87eb1402190c38c400f80320024009800f002612ac00b402580320024009803b001a123c0114021890a013a00ec48516b1006e0528019000a00040399343030d003e19e800f061d005e16483351032) (ReplayFast.packedGroup 2 0x32002400180190002004404c84af096e2982001c0bf0091000600c800104d60054015800104d6005400680130036000c24180228003006400280010012001c039923f014a006c0e4801f0c62003c00584dd154a06dc22d80cf070a0064002800700e6003400584dd088e003c004801b003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36593 : (runProg 6 (evenMask 217) (s36593,get4 s36593 0) p36593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 45] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6535 := (m.poolC false [29, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h28 h31 h32 h42 h47 h64 h78 h86 h87 h94 h96 h103 h106 h110 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36593 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3884,(R (R Z7726 u28 28) u64 64),(R u1 Z10 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5289 u87 87) u124 124),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u57 Z2095 57),(R (R Z5735 u103 103) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2927 57),Z6905,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4380 u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1317,Z5391,Z1317,Z1317⟩,⟨Z2351,Z5839,Z2351,Z2351⟩,⟨Z3158,Z7038,Z3158,Z3158⟩⟩,⟨⟨(R Z461 u14 14),Z4614,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 Z1620 32),Z5490,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2602,(R Z6218 u110 110),Z2602,Z2602⟩,⟨Z3506,(R Z7277 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R u78 Z797 78),Z4731,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u53 Z1877 53),(R Z5584 u124 124),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2751 117),(R Z6538 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3733,(R Z7484 u110 110),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4228 u87 87),(R (R Z7755 u94 94) u110 110),(R u65 Z31 65)⟩,⟨Z1130,(R Z5306 u87 87),Z1130,Z1130⟩,⟨(R u42 Z2157 42),(R (R Z5751 u103 103) u124 124),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u121 Z2945 121),(R Z6935 u28 28),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4417,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1368,Z5408,Z1368,Z1368⟩,⟨(R u47 (R u15 Z2410 15) 47),Z5859,(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨(R Z3258 u111 111),(R (R Z7124 u28 28) u110 110),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u4 Z551 4),Z4644,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u42 Z1717 42),Z5524,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2666,Z6326,Z2666,Z2666⟩,⟨Z3572,(R (R Z7343 u28 28) u94 94),Z3572,Z3572⟩⟩,⟨⟨(R u86 Z891 86),(R Z5213 u87 87),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1942,Z5676,Z1942,Z1942⟩,⟨(R u117 Z2787 117),Z6610,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3778,(R (R Z7584 u28 28) u110 110),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4266,(R (R Z7792 u31 31) u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u32 Z1202 32),Z5331,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2239,(R Z5804 u124 124),Z2239,Z2239⟩,⟨Z2999,(R Z6973 u31 31),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z345 4),(R Z4502 u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1441 u96 96),Z5430,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u47 Z2458 47),Z5982,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3331,(R Z7172 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z615 15),Z4680,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1789,(R Z5541 u103 103),Z1789,Z1789⟩,⟨Z2705,Z6430,Z2705,Z2705⟩,⟨Z3616,(R Z7414 u31 31),Z3616,Z3616⟩⟩,⟨⟨Z941,(R Z5233 u87 87),Z941,Z941⟩,⟨Z1984,Z5692,Z1984,Z1984⟩,⟨(R u117 Z2843 117),(R Z6686 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3827,(R (R Z7659 u31 31) u64 64),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4316,(R Z7826 u64 64),(R u68 Z165 68)⟩,⟨(R u121 Z1274 121),(R Z5365 u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2291 u106 106) u124 124),Z5823,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 Z3041 121),(R Z7001 u31 31),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z384,(R (R Z4542 u103 103) u124 124),Z384,Z384⟩,⟨(R Z1495 u94 94),(R Z5463 u103 103),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z6099 u64 64),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3382,(R Z7227 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4708,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u4 Z1834 4),Z5567,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2732 53),(R (R Z6494 u28 28) u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3684,(R Z7447 u94 94),Z3684,Z3684⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z5263 u87 87) u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2068,(R Z5718 u103 103),Z2068,Z2068⟩,⟨Z2902,(R (R Z6835 u28 28) u110 110),Z2902,Z2902⟩,⟨Z3861,(R (R (R Z7696 u28 28) u64 64) u94 94),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4194 u87 87),(R (R Z7733 u31 31) u94 94),(R u1 Z18 1)⟩,⟨(R u117 Z1069 117),(R Z5294 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2126 121),(R Z5739 u103 103),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2931 121),Z6909,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4392,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1334,Z5395,Z1334,Z1334⟩,⟨(R u42 Z2359 42),Z5843,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3183,(R Z7078 u110 110),Z3183,Z3183⟩⟩,⟨⟨Z493,Z4622,Z493,Z493⟩,⟨(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z5494,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64)⟩,⟨Z2611,Z6246,Z2611,Z2611⟩,⟨Z3539,(R Z7286 u64 64),Z3539,Z3539⟩⟩,⟨⟨(R u1 Z814 1),(R Z5199 u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1888 53),(R Z5655 u103 103),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2755 53),(R (R Z6554 u94 94) u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3739,(R Z7516 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z35,(R Z4236 u87 87),(R (R Z7764 u94 94) u110 110),Z35⟩,⟨Z1139,(R (R Z5310 u87 87) u124 124),Z1139,Z1139⟩,⟨Z2189,Z5791,Z2189,Z2189⟩,⟨(R u57 (R u42 Z2949 42) 57),Z6939,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4472 u103 103),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1375,Z5413,Z1375,Z1375⟩,⟨(R u47 (R u15 Z2414 15) 47),Z5864,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨(R Z3263 u111 111),(R Z7132 u94 94),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u4 Z564 4),Z4652,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1735,Z5528,Z1735,Z1735⟩,⟨Z2672,(R Z6346 u64 64),Z2672,Z2672⟩,⟨Z3579,(R (R Z7352 u28 28) u64 64),Z3579,Z3579⟩⟩,⟨⟨(R u86 Z897 86),(R Z5217 u87 87),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1949,Z5680,Z1949,Z1949⟩,⟨(R u53 Z2807 53),Z6630,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3784,(R (R Z7601 u31 31) u110 110),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4286,Z7801,(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5336,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u42 Z2243 42),(R Z5811 u124 124),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z3003 57),(R (R Z6983 u28 28) u31 31),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4512,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5447,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2465,(R Z6014 u110 110),Z2465,Z2465⟩,⟨Z3351,(R Z7184 u110 110),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z634 78),Z4686,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1813 u103 103),Z5555,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2716 u124 124),(R Z6446 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3621,Z7429,Z3621,Z3621⟩⟩,⟨⟨(R Z964 u87 87),(R Z5250 u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2000,Z5696,Z2000,Z2000⟩,⟨Z2869,(R Z6710 u64 64),Z2869,Z2869⟩,⟨Z3831,(R Z7677 u64 64),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4340,(R Z7836 u64 64),(R u68 Z169 68)⟩,⟨(R u121 Z1280 121),(R Z5369 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,Z5827,Z2295,Z2295⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7007 u31 31),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4548 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1499,Z5476,Z1499,Z1499⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6126 u28 28),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3422,(R (R Z7239 u28 28) u31 31),Z3422,Z3422⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z4714,(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u68 Z1848 68),Z5571,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2737 117),(R Z6502 u28 28),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3692,(R Z7453 u31 31),Z3692,Z3692⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z5267 u87 87) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2076,(R (R Z5722 u103 103) u124 124),Z2076,Z2076⟩,⟨Z2906,(R (R Z6855 u31 31) u64 64),Z2906,Z2906⟩,⟨Z3868,(R (R (R Z7704 u28 28) u31 31) u64 64),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4208 u87 87),(R (R Z7739 u31 31) u94 94),(R u65 Z23 65)⟩,⟨(R u86 Z1118 86),(R Z5298 u87 87),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u42 Z2140 42),(R Z5743 u103 103),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2936 121),(R Z6916 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z225,Z4398,Z225,Z225⟩,⟨Z1338,Z5399,Z1338,Z1338⟩,⟨(R u47 Z2402 47),Z5849,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7107 u28 28),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨Z517,Z4628,Z517,Z517⟩,⟨(R u65 Z1689 65),Z5498,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,(R Z6278 u110 110),Z2635,Z2635⟩,⟨Z3547,(R Z7298 u31 31),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z840 65),(R Z5203 u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1914 117),(R Z5659 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2761 53),(R (R Z6567 u64 64) u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3754,(R (R Z7521 u28 28) u64 64),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4244 u87 87) u124 124),(R (R Z7772 u31 31) u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1154 u31 31),Z5319,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u47 Z2207 47),Z5795,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z2953 57),Z6944,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4488,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1388,Z5417,Z1388,Z1388⟩,⟨(R u47 Z2418 47),Z5868,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3304,(R Z7139 u31 31),Z3304,Z3304⟩⟩,⟨⟨(R u68 Z581 68),(R Z4662 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1761,(R Z5533 u103 103),Z1761,Z1761⟩,⟨Z2680,Z6374,Z2680,Z2680⟩,⟨Z3594,(R (R Z7369 u31 31) u64 64),Z3594,Z3594⟩⟩,⟨⟨Z905,(R (R Z5224 u87 87) u103 103),Z905,Z905⟩,⟨Z1963,(R Z5684 u124 124),Z1963,Z1963⟩,⟨(R u53 Z2817 53),Z6646,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3792,(R (R Z7634 u28 28) u31 31),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4296,(R Z7811 u64 64),(R u4 Z154 4)⟩,⟨(R u57 Z1248 57),Z5354,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u42 Z2254 42),(R Z5815 u124 124),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 Z3013 57),(R Z6987 u28 28),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4525 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1455,Z5452,Z1455,Z1455⟩,⟨(R Z2480 u64 64),Z6054,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3357,(R Z7192 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z679 78),Z4692,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1817 u103 103),Z5559,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2722 53),Z6474,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3645,(R (R Z7435 u28 28) u31 31),Z3645,Z3645⟩⟩,⟨⟨(R Z969 u87 87),(R Z5254 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2038,Z5701,Z2038,Z2038⟩,⟨(R Z2883 u64 64),(R Z6737 u28 28),(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3837,(R (R Z7684 u64 64) u110 110),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4360 u124 124),(R (R Z7845 u64 64) u110 110),(R u68 Z173 68)⟩,⟨Z1296,Z5382,Z1296,Z1296⟩,⟨Z2339,Z5831,Z2339,Z2339⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7021 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4594,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1513 32),Z5481,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6150,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3489,(R (R Z7253 u94 94) u110 110),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z716 15),Z4720,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1857 68),Z5575,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2742 117),(R (R Z6518 u28 28) u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3710,(R (R Z7460 u31 31) u64 64),Z3710,Z3710⟩⟩,⟨⟨(R u68 Z1015 68),(R Z5281 u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2080 u103 103),(R Z5726 u103 103),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2910,(R Z6883 u64 64),Z2910,Z2910⟩,⟨Z3876,(R (R Z7711 u28 28) u64 64),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4221 u87 87),(R (R Z7744 u94 94) u110 110),(R u65 Z27 65)⟩,⟨(R u86 Z1125 86),(R Z5302 u87 87),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u42 Z2149 42),(R (R Z5747 u103 103) u124 124),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u121 Z2940 121),Z6927,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),(R Z4410 u124 124),(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5403,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u47 Z2406 47),(R Z5854 u124 124),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7119 u28 28) u31 31),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R Z541 u79 79),Z4635,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u65 Z1700 65),(R Z5506 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2661,(R Z6306 u28 28),Z2661,Z2661⟩,⟨Z3564,(R Z7331 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z864,(R Z5207 u87 87),Z864,Z864⟩,⟨Z1925,Z5672,Z1925,Z1925⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6594 u31 31),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,⟨Z3762,(R Z7548 u110 110),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4250 u87 87),(R (R Z7783 u31 31) u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u32 Z1190 32),(R Z5324 u124 124),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2225,(R Z5799 u124 124),Z2225,Z2225⟩,⟨(R u121 Z2977 121),Z6964,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4494,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1392,Z5425,Z1392,Z1392⟩,⟨(R u47 Z2422 47),(R Z5872 u124 124),(R u47 Z2422 47),(R u47 Z2422 47)⟩,⟨(R (R Z3315 u96 96) u124 124),(R Z7151 u64 64),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨(R u68 Z589 68),Z4670,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1765,(R Z5537 u103 103),Z1765,Z1765⟩,⟨Z2693,(R Z6414 u31 31),Z2693,Z2693⟩,⟨Z3602,(R Z7400 u28 28),Z3602,Z3602⟩⟩,⟨⟨Z922,(R Z5229 u87 87),Z922,Z922⟩,⟨(R Z1974 u110 110),Z5688,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2821 53),Z6666,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3806,(R Z7641 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4308,Z7821,(R u68 Z161 68)⟩,⟨(R u121 Z1265 121),(R Z5360 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2273,Z5819,Z2273,Z2273⟩,⟨(R u121 Z3037 121),(R (R Z6992 u31 31) u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4538 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1471 u31 31),(R Z5458 u103 103),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2500,(R Z6086 u110 110),Z2500,Z2500⟩,⟨Z3375,(R Z7198 u110 110),Z3375,Z3375⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4704,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u4 Z1827 4),(R Z5563 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2726 53),(R Z6480 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3674,(R (R Z7440 u28 28) u110 110),Z3674,Z3674⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5259 u87 87) u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2052,(R Z5705 u124 124),Z2052,Z2052⟩,⟨Z2894,(R Z6828 u64 64),Z2894,Z2894⟩,⟨Z3854,(R (R Z7691 u28 28) u94 94),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4374,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1312 u28 28),(R Z5387 u124 124),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2346 u110 110),(R Z5835 u124 124),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7026 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4604,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5485 u124 124),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2581,Z6174,Z2581,Z2581⟩,⟨Z3496,(R (R Z7261 u31 31) u110 110),Z3496,Z3496⟩⟩,⟨⟨Z758,(R Z4727 u124 124),Z758,Z758⟩,⟨(R u68 Z1863 68),Z5580,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2747 117),(R (R Z6531 u28 28) u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3719,(R Z7475 u110 110),Z3719,Z3719⟩⟩,⟨⟨(R u53 Z1039 53),(R Z5285 u87 87),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5730 u103 103),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2918 57),Z6895,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3880,(R (R Z7719 u28 28) u110 110),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3886,(R (R Z7728 u28 28) u110 110),(R u1 Z12 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5290 u87 87),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u121 Z2121 121),(R Z5736 u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2928 57),(R Z6906 u28 28),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4386,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1328,Z5392,Z1328,Z1328⟩,⟨(R u42 Z2353 42),(R Z5840 u124 124),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R Z3179 u64 64),(R Z7042 u28 28),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z472 78),Z4616,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R Z5491 u124 124),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64)⟩,⟨Z2607,Z6226,Z2607,Z2607⟩,⟨Z3517,(R Z7282 u64 64),Z3517,Z3517⟩⟩,⟨⟨(R u78 Z799 78),Z4732,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u53 Z1879 53),(R Z5585 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2752 117),(R Z6549 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3735,(R (R Z7485 u64 64) u110 110),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4230 u87 87),(R (R Z7758 u64 64) u94 94),(R u65 Z32 65)⟩,⟨Z1132,(R (R Z5307 u87 87) u124 124),Z1132,Z1132⟩,⟨(R u42 Z2159 42),(R Z5752 u103 103),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z2946,(R Z6936 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u86 Z270 86),Z4418,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1372,(R Z5409 u124 124),Z1372,Z1372⟩,⟨(R u47 (R u15 Z2411 15) 47),(R Z5860 u124 124),(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨Z3259,(R Z7126 u28 28),Z3259,Z3259⟩⟩,⟨⟨(R u4 Z555 4),Z4646,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u42 Z1723 42),Z5525,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2667,Z6330,Z2667,Z2667⟩,⟨Z3574,(R (R Z7344 u28 28) u31 31),Z3574,Z3574⟩⟩,⟨⟨Z892,(R Z5214 u87 87),Z892,Z892⟩,⟨Z1945,(R Z5677 u124 124),Z1945,Z1945⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6614 u110 110),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,⟨Z3780,(R Z7586 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4270 u103 103),(R (R (R Z7793 u31 31) u64 64) u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1205 u22 22),Z5332,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2240 u111 111),Z5807,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3000 57),(R Z6978 u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4504 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5443 u103 103),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u47 Z2459 47),Z5998,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3337,Z7173,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z631 78),(R Z4682 u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1790,Z5551,Z1790,Z1790⟩,⟨(R Z2713 u124 124),(R Z6434 u110 110),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3617,(R Z7419 u110 110),Z3617,Z3617⟩⟩,⟨⟨Z945,(R Z5234 u87 87),Z945,Z945⟩,⟨(R u47 Z1986 47),Z5693,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R (R Z2857 u87 87) u103 103),(R Z6694 u110 110),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩,⟨Z3828,(R Z7663 u110 110),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4322,(R (R Z7829 u64 64) u110 110),(R u68 Z166 68)⟩,⟨(R u121 Z1276 121),(R Z5366 u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2292 u106 106) u124 124),Z5824,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3060,(R Z7002 u31 31),Z3060,Z3060⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4543 u103 103) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1496 u94 94),Z5473,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2506 u110 110),Z6102,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3413,(R Z7234 u110 110),Z3413,Z3413⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z4710 u124 124),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u4 Z1836 4),Z5568,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2734 53),(R (R Z6495 u28 28) u94 94),(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3689,(R Z7448 u94 94),Z3689,Z3689⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z5264 u87 87) u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2070,(R Z5719 u103 103),Z2070,Z2070⟩,⟨Z2903,(R Z6837 u28 28),Z2903,Z2903⟩,⟨Z3862,(R (R Z7699 u28 28) u31 31),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4198 u87 87),(R (R Z7735 u31 31) u94 94),(R u65 Z20 65)⟩,⟨(R u86 Z1105 86),(R (R Z5295 u87 87) u124 124),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u121 Z2128 121),(R (R Z5740 u103 103) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2932 121),Z6912,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4394,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1335 u94 94),Z5396,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u42 Z2360 42),Z5845,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R Z3184 u64 64),(R Z7086 u31 31),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u15 Z500 15),Z4623,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1659,Z5495,Z1659,Z1659⟩,⟨Z2613,Z6262,Z2613,Z2613⟩,⟨Z3540,(R (R Z7289 u64 64) u110 110),Z3540,Z3540⟩⟩,⟨⟨(R u1 Z817 1),(R Z5200 u87 87),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1903 117),(R Z5656 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2756 53),(R Z6562 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3741,(R Z7517 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4238 u87 87),(R (R (R Z7765 u64 64) u94 94) u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1141,(R (R Z5311 u87 87) u124 124),Z1141,Z1141⟩,⟨(R u47 Z2194 47),Z5792,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z2950 57),Z6940,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z301 15),Z4480,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1379,Z5414,Z1379,Z1379⟩,⟨(R u47 Z2415 47),Z5865,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3292,(R (R Z7133 u94 94) u110 110),Z3292,Z3292⟩⟩,⟨⟨(R u68 Z574 68),Z4656,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1741,(R Z5529 u124 124),Z1741,Z1741⟩,⟨Z2677,Z6350,Z2677,Z2677⟩,⟨Z3589,(R (R Z7358 u94 94) u110 110),Z3589,Z3589⟩⟩,⟨⟨Z899,(R (R Z5219 u87 87) u124 124),Z899,Z899⟩,⟨Z1950,Z5681,Z1950,Z1950⟩,⟨(R u53 Z2808 53),Z6633,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3786,(R Z7617 u64 64),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4288,(R Z7804 u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1235,Z5338,Z1235,Z1235⟩,⟨(R u42 Z2245 42),Z5812,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z3010 57),(R Z6984 u28 28),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4520 u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5448,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2467,Z6030,Z2467,Z2467⟩,⟨Z3352,(R Z7187 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z635 78),Z4687,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1814 u103 103),(R Z5556 u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2717 u124 124),(R Z6447 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3633,(R Z7430 u110 110),Z3633,Z3633⟩⟩,⟨⟨(R Z966 u87 87),(R Z5251 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2030,Z5697,Z2030,Z2030⟩,⟨Z2878,Z6719,Z2878,Z2878⟩,⟨Z3832,(R Z7678 u110 110),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4346,(R Z7838 u110 110),(R u68 Z170 68)⟩,⟨Z1288,(R (R Z5370 u103 103) u124 124),Z1288,Z1288⟩,⟨(R u47 Z2296 47),Z5828,(R u47 Z2296 47),(R u47 Z2296 47)⟩,⟨(R Z3076 u28 28),(R (R Z7008 u31 31) u64 64),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4550 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1501 32),Z5477,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6138,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3424,(R (R Z7244 u28 28) u110 110),Z3424,Z3424⟩⟩,⟨⟨(R u15 Z710 15),Z4715,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1851 68),Z5572,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2738 117),(R Z6513 u28 28),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3696,(R Z7455 u31 31),Z3696,Z3696⟩⟩,⟨⟨(R u68 Z1010 68),(R Z5277 u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2077 u103 103),(R Z5723 u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2907,(R Z6862 u64 64),Z2907,Z2907⟩,⟨Z3873,(R Z7707 u28 28),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4210 u87 87) u103 103),(R (R (R Z7740 u31 31) u64 64) u94 94),(R u65 Z24 65)⟩,⟨(R u86 Z1121 86),(R Z5299 u87 87),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u42 Z2141 42),(R (R Z5744 u103 103) u124 124),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u121 Z2937 121),Z6917,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z228,Z4400,Z228,Z228⟩,⟨(R Z1339 u94 94),(R Z5400 u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u47 Z2403 47),(R Z5850 u124 124),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R (R Z3208 u94 94) u110 110),(R Z7109 u31 31),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨Z529,Z4632,Z529,Z529⟩,⟨(R u65 Z1692 65),Z5501,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,Z6294,Z2645,Z2645⟩,⟨Z3550,Z7302,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z843 65),(R Z5204 u87 87),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1917 117),(R (R Z5660 u103 103) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2780 117),(R (R Z6568 u64 64) u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3756,(R (R Z7535 u31 31) u110 110),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4245 u87 87),(R (R Z7775 u31 31) u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1155 u31 31),Z5320,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2213,Z5796,Z2213,Z2213⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z6945 u64 64),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z4490,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1389,Z5419,Z1389,Z1389⟩,⟨(R u47 (R u15 Z2419 15) 47),(R Z5869 u124 124),(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7140 u31 31),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4664 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1762 u106 106),(R Z5534 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2681,Z6378,Z2681,Z2681⟩,⟨Z3595,(R Z7387 u64 64),Z3595,Z3595⟩⟩,⟨⟨(R u86 Z908 86),(R Z5226 u87 87),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1971 u110 110),Z5685,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2818 53),(R Z6650 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3801,(R Z7637 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4300,(R (R Z7814 u64 64) u110 110),(R u4 Z158 4)⟩,⟨(R u57 Z1253 57),Z5355,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u42 Z2256 42),Z5816,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 Z3014 57),(R (R Z6988 u28 28) u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4528 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1464,Z5453,Z1464,Z1464⟩,⟨Z2497,(R Z6058 u28 28),Z2497,Z2497⟩,⟨Z3359,(R Z7193 u31 31),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z680 78),Z4696,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1818,Z5560,Z1818,Z1818⟩,⟨(R u53 Z2723 53),(R Z6477 u110 110),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3649,(R Z7436 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z970,(R (R Z5255 u87 87) u124 124),Z970,Z970⟩,⟨Z2042,(R Z5702 u124 124),Z2042,Z2042⟩,⟨(R Z2884 u64 64),Z6740,(R Z2884 u64 64),(R Z2884 u64 64)⟩,⟨Z3839,(R Z7687 u64 64),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4364,(R Z7848 u64 64),(R u68 Z174 68)⟩,⟨Z1305,Z5383,Z1305,Z1305⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z5832 u124 124),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7022,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4596,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1525 u14 14) u22 22),Z5482,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2560,(R Z6154 u110 110),Z2560,Z2560⟩,⟨Z3491,(R (R Z7256 u64 64) u94 94),Z3491,Z3491⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z4722 u124 124),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u68 Z1859 68),Z5576,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2743 117),(R (R Z6519 u28 28) u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3712,(R Z7464 u110 110),Z3712,Z3712⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z5282 u87 87) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2081 u103 103),(R Z5727 u103 103),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2911,Z6884,Z2911,Z2911⟩,⟨Z3877,(R Z7712 u28 28),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4222 u87 87),(R (R Z7747 u64 64) u94 94),(R u65 Z28 65)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z5303 u87 87),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u42 Z2151 42),(R Z5748 u103 103),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2942 121),(R Z6928 u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R Z4412 u124 124),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5404,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u47 Z2407 47),Z5855,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3244,(R Z7120 u28 28),Z3244,Z3244⟩⟩,⟨⟨(R Z544 u79 79),Z4636,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u65 Z1703 65),Z5508,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2662,(R Z6310 u94 94),Z2662,Z2662⟩,⟨Z3566,(R Z7332 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z879,(R Z5208 u87 87),Z879,Z879⟩,⟨Z1935,Z5673,Z1935,Z1935⟩,⟨(R u117 Z2784 117),(R (R Z6600 u31 31) u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3763,(R Z7574 u110 110),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z88,(R Z4252 u87 87),(R (R Z7786 u31 31) u64 64),Z88⟩,⟨(R u32 Z1191 32),Z5326,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2236 u111 111),Z5800,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2979 121),(R Z6967 u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4496,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1393,Z5427,Z1393,Z1393⟩,⟨Z2454,Z5954,Z2454,Z2454⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z7162 u64 64),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u68 Z590 68),Z4672,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1782,(R Z5538 u103 103),Z1782,Z1782⟩,⟨Z2698,Z6418,Z2698,Z2698⟩,⟨Z3613,Z7403,Z3613,Z3613⟩⟩,⟨⟨Z935,(R Z5230 u87 87),Z935,Z935⟩,⟨(R Z1975 u110 110),Z5689,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2822 53),(R Z6670 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3809,(R (R Z7642 u28 28) u64 64),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4310,(R Z7822 u64 64),(R u68 Z162 68)⟩,⟨(R u121 Z1268 121),Z5361,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2275,(R Z5820 u124 124),Z2275,Z2275⟩,⟨(R u121 Z3038 121),(R Z6993 u94 94),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4539 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1472,(R Z5460 u103 103),Z1472,Z1472⟩,⟨(R (R Z2501 u110 110) u111 111),Z6094,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3376,Z7200,Z3376,Z3376⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4705,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u4 Z1828 4),Z5564,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),(R Z6490 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3675,(R Z7442 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5260 u87 87) u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2055,(R Z5706 u124 124),Z2055,Z2055⟩,⟨Z2895,(R (R Z6830 u28 28) u31 31),Z2895,Z2895⟩,⟨Z3858,(R (R Z7692 u28 28) u94 94),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4376,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1313,Z5388,Z1313,Z1313⟩,⟨(R Z2347 u111 111),(R Z5836 u124 124),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7030 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z436,Z4606,Z436,Z436⟩,⟨(R (R Z1602 u79 79) u96 96),Z5486,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2582,Z6202,Z2582,Z2582⟩,⟨Z3498,(R Z7263 u31 31),Z3498,Z3498⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4728 u124 124),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u68 Z1864 68),(R Z5581 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2748 117),(R (R Z6533 u31 31) u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3726,(R Z7478 u64 64),Z3726,Z3726⟩⟩,⟨⟨(R u53 Z1041 53),(R Z5286 u87 87),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z5731 u103 103),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z2920 57),(R Z6900 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3881,(R (R Z7722 u28 28) u64 64),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z3906 u87 87),(R (R (R Z7729 u28 28) u64 64) u110 110),(R u1 Z14 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5291 u87 87),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u121 Z2123 121),(R Z5737 u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),(R Z6907 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4388,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1329,Z5393,Z1329,Z1329⟩,⟨(R u42 Z2354 42),Z5841,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R Z3180 u64 64),(R Z7057 u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z478 78),Z4620,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z5492,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64)⟩,⟨Z2608,Z6234,Z2608,Z2608⟩,⟨Z3536,(R Z7283 u110 110),Z3536,Z3536⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5193 u87 87),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u53 Z1881 53),Z5586,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2753,(R Z6550 u94 94),Z2753,Z2753⟩,⟨Z3737,(R Z7488 u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4232 u87 87),(R (R Z7759 u94 94) u110 110),(R u65 Z33 65)⟩,⟨Z1135,(R Z5308 u87 87),Z1135,Z1135⟩,⟨(R u42 Z2161 42),Z5789,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u57 Z2947 57),(R Z6937 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4419,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1373,Z5410,Z1373,Z1373⟩,⟨(R u47 Z2412 47),(R Z5861 u124 124),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨(R Z3260 u111 111),(R (R Z7127 u28 28) u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u4 Z557 4),Z4648,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u42 Z1726 42),Z5526,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2668,(R Z6334 u110 110),Z2668,Z2668⟩,⟨Z3575,(R Z7348 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z894,(R Z5215 u87 87),Z894,Z894⟩,⟨Z1947,Z5678,Z1947,Z1947⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6622,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,⟨Z3782,(R (R Z7587 u28 28) u64 64),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4278,(R (R Z7796 u31 31) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1221 86),Z5333,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2241 u111 111),(R Z5808 u124 124),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3001 57),(R Z6981 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4508,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5445,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u47 Z2461 47),Z6006,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3339,(R Z7179 u31 31),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z632 78),(R Z4684 u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1799,Z5552,Z1799,Z1799⟩,⟨(R Z2714 u124 124),Z6442,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3619,(R Z7422 u64 64),Z3619,Z3619⟩⟩,⟨⟨Z952,(R (R Z5247 u87 87) u103 103),Z952,Z952⟩,⟨(R u47 Z1992 47),Z5694,(R u47 Z1992 47),(R u47 Z1992 47)⟩,⟨Z2859,(R (R Z6697 u64 64) u110 110),Z2859,Z2859⟩,⟨Z3829,(R Z7666 u64 64),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4324,(R Z7832 u64 64),(R u68 Z167 68)⟩,⟨(R u121 Z1277 121),(R Z5367 u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2293 u124 124),(R Z5825 u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3073 u64 64),(R Z7003 u31 31),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4544 u103 103) u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1497 u94 94),Z5474,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6110,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3417,(R Z7237 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z706 15),(R Z4712 u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1837 4),(R Z5569 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2735 53),(R (R Z6497 u28 28) u31 31),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3690,(R (R Z7449 u94 94) u110 110),Z3690,Z3690⟩⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5265 u87 87) u103 103) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2071,(R Z5720 u103 103),Z2071,Z2071⟩,⟨Z2904,(R (R Z6838 u28 28) u64 64),Z2904,Z2904⟩,⟨Z3864,(R (R Z7700 u28 28) u31 31),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4200 u87 87),(R (R Z7736 u31 31) u94 94),(R u65 Z21 65)⟩,⟨(R u86 Z1108 86),(R Z5296 u87 87),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2131 u106 106),(R Z5741 u103 103),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2933 121),(R Z6913 u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z218 65),Z4395,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1336 u94 94),Z5397,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2362,(R Z5847 u124 124),Z2362,Z2362⟩,⟨(R Z3205 u110 110),Z7087,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u15 Z506 15),Z4624,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u1 Z1663 1),(R Z5496 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6270,Z2623,Z2623⟩,⟨Z3543,(R Z7292 u64 64),Z3543,Z3543⟩⟩,⟨⟨(R u1 Z819 1),(R Z5201 u87 87),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u117 Z1905 117),(R Z5657 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2758 53),(R (R Z6565 u64 64) u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3750,(R (R Z7518 u28 28) u110 110),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4240 u87 87),(R (R Z7768 u64 64) u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1151 u31 31),(R Z5312 u87 87),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u47 Z2196 47),(R Z5793 u124 124),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2951 57),Z6941,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z304,Z4482,Z304,Z304⟩,⟨Z1384,(R Z5415 u124 124),Z1384,Z1384⟩,⟨(R u47 (R u15 Z2416 15) 47),(R Z5866 u124 124),(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨Z3293,(R (R Z7136 u64 64) u94 94),Z3293,Z3293⟩⟩,⟨⟨(R u68 Z577 68),Z4658,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1744,Z5530,Z1744,Z1744⟩,⟨Z2678,(R Z6358 u28 28),Z2678,Z2678⟩,⟨Z3591,(R (R Z7361 u64 64) u94 94),Z3591,Z3591⟩⟩,⟨⟨(R u86 Z901 86),(R Z5220 u87 87),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1951,Z5682,Z1951,Z1951⟩,⟨(R u53 Z2809 53),Z6634,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3787,(R (R Z7629 u64 64) u110 110),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4290,Z7806,(R u4 Z152 4)⟩,⟨(R u57 Z1239 57),Z5339,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2246 42),Z5813,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u57 Z3011 57),(R Z6985 u28 28),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4522 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1447,Z5450,Z1447,Z1447⟩,⟨Z2469,Z6034,Z2469,Z2469⟩,⟨Z3353,Z7190,Z3353,Z3353⟩⟩,⟨⟨Z644,Z4688,Z644,Z644⟩,⟨Z1815,Z5557,Z1815,Z1815⟩,⟨(R Z2718 u124 124),(R Z6450 u28 28),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3635,(R Z7433 u64 64),Z3635,Z3635⟩⟩,⟨⟨Z967,(R Z5252 u87 87),Z967,Z967⟩,⟨Z2032,Z5698,Z2032,Z2032⟩,⟨(R Z2880 u64 64),(R Z6720 u28 28),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3833,(R Z7681 u64 64),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4354,(R (R Z7839 u64 64) u110 110),(R u68 Z171 68)⟩,⟨Z1293,(R Z5371 u103 103),Z1293,Z1293⟩,⟨(R u47 Z2299 47),(R Z5829 u124 124),(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7015 u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4552 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1504 32),(R Z5478 u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6142,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3430,(R (R Z7247 u28 28) u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z4716,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u68 Z1853 68),Z5573,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2740 117),(R Z6515 u28 28),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3707,(R (R Z7457 u31 31) u110 110),Z3707,Z3707⟩⟩,⟨⟨(R u68 Z1012 68),(R Z5278 u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2078 u103 103),(R Z5724 u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2908,(R Z6873 u64 64),Z2908,Z2908⟩,⟨Z3874,(R (R Z7708 u28 28) u110 110),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4211 u87 87) u103 103),(R Z7742 u94 94),(R u65 Z25 65)⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R Z5300 u87 87) u124 124),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u42 Z2143 42),(R Z5745 u103 103),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u121 Z2938 121),(R Z6921 u28 28),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4406,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R Z1340 u94 94),Z5401,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u47 Z2404 47),(R Z5851 u124 124),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7117 u64 64),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z535,Z4633,Z535,Z535⟩,⟨(R u65 Z1694 65),Z5504,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2649,Z6298,Z2649,Z2649⟩,⟨Z3553,(R Z7303 u110 110),Z3553,Z3553⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5205 u87 87) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1919 u103 103),(R Z5661 u103 103),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2781 117),(R Z6570 u31 31),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3760,(R (R Z7538 u31 31) u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4246 u87 87),(R Z7776 u31 31),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1182,Z5321,Z1182,Z1182⟩,⟨Z2219,Z5797,Z2219,Z2219⟩,⟨(R u57 Z2955 57),Z6957,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4492,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1390,Z5422,Z1390,Z1390⟩,⟨(R u47 (R u15 Z2420 15) 47),(R Z5870 u124 124),(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨(R (R Z3313 u96 96) u124 124),(R (R Z7141 u31 31) u110 110),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u68 Z586 68),Z4666,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1763 u106 106),(R Z5535 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2683,Z6394,Z2683,Z2683⟩,⟨Z3596,(R (R Z7394 u64 64) u110 110),Z3596,Z3596⟩⟩,⟨⟨Z914,(R Z5227 u87 87),Z914,Z914⟩,⟨(R Z1972 u110 110),Z5686,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2819 53),Z6654,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3803,(R Z7638 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4302 u124 124),(R Z7817 u64 64),(R u68 Z159 68)⟩,⟨(R u57 Z1254 57),Z5356,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u42 Z2258 42),Z5817,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u57 Z3015 57),(R Z6990 u28 28),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4536 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1469 u31 31),(R Z5455 u103 103),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2498,Z6070,Z2498,Z2498⟩,⟨Z3372,Z7194,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z683 78),(R Z4698 u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u4 Z1822 4),Z5561,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),(R Z6478 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3651,(R Z7438 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u4 Z973 4),(R Z5256 u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2044,Z5703,Z2044,Z2044⟩,⟨(R Z2885 u64 64),(R Z6782 u28 28),(R Z2885 u64 64),(R Z2885 u64 64)⟩,⟨Z3840,(R (R (R Z7688 u28 28) u31 31) u94 94),Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z175,Z4366,(R (R Z7851 u64 64) u110 110),Z175⟩,⟨(R Z1310 u28 28),Z5385,(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R (R Z2344 u110 110) u111 111),Z5833,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7023 u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4598,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1592,Z5483,Z1592,Z1592⟩,⟨Z2573,Z6162,Z2573,Z2573⟩,⟨Z3493,(R Z7257 u31 31),Z3493,Z3493⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z4724 u124 124),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u68 Z1860 68),Z5577,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2744 117),(R (R Z6529 u28 28) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3713,Z7468,Z3713,Z3713⟩⟩,⟨⟨Z1023,(R Z5283 u87 87),Z1023,Z1023⟩,⟨Z2082,(R Z5728 u103 103),Z2082,Z2082⟩,⟨(R u57 Z2914 57),Z6886,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3878,(R (R Z7714 u28 28) u110 110),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4223 u87 87),(R (R Z7753 u64 64) u94 94),(R u65 Z29 65)⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R Z5304 u87 87) u124 124),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u42 Z2153 42),(R Z5749 u103 103),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u121 Z2943 121),(R Z6931 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4414,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5406,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u47 (R u15 Z2408 15) 47),Z5856,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨Z3246,(R Z7122 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R Z545 u79 79),(R Z4638 u124 124),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1706,(R Z5521 u103 103),Z1706,Z1706⟩,⟨Z2663,Z6318,Z2663,Z2663⟩,⟨Z3568,(R Z7334 u31 31),Z3568,Z3568⟩⟩,⟨⟨(R Z885 u22 22),(R Z5210 u87 87),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1937,Z5674,Z1937,Z1937⟩,⟨(R u117 Z2785 117),Z6602,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3775,(R Z7580 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4254,(R (R Z7787 u31 31) u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1192,Z5328,Z1192,Z1192⟩,⟨(R Z2237 u111 111),Z5801,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z2981 121),(R Z6970 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4498,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1422,(R Z5428 u124 124),Z1422,Z1422⟩,⟨(R u47 Z2455 47),Z5962,(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3317,(R Z7166 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z592 68),Z4676,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1787,(R (R Z5539 u103 103) u124 124),Z1787,Z1787⟩,⟨Z2699,Z6422,Z2699,Z2699⟩,⟨Z3614,(R Z7407 u110 110),Z3614,Z3614⟩⟩,⟨⟨Z938,(R Z5231 u87 87),Z938,Z938⟩,⟨(R Z1976 u110 110),(R Z5690 u124 124),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2833 117),(R Z6674 u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3823,(R Z7655 u31 31),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4312,(R Z7823 u110 110),(R u68 Z163 68)⟩,⟨(R u121 Z1270 121),Z5362,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2289 u106 106) u124 124),Z5821,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u121 Z3039 121),(R (R Z6997 u94 94) u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4540 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1473 u31 31),(R (R Z5461 u103 103) u124 124),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z6097 u64 64),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3378,(R Z7201 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4706,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u4 Z1831 4),Z5565,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),(R Z6492 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3677,(R (R Z7443 u28 28) u64 64),Z3677,Z3677⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5261 u87 87) u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2056,Z5707,Z2056,Z2056⟩,⟨Z2899,(R Z6831 u28 28),Z2899,Z2899⟩,⟨Z3859,(R (R (R Z7693 u28 28) u94 94) u110 110),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4378 u103 103),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1314 u28 28),Z5389,(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R u42 Z2349 42),Z5837,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7033 u64 64) u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z440,Z4608,Z440,Z440⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5487,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2585,Z6206,Z2585,Z2585⟩,⟨Z3501,(R (R Z7264 u31 31) u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4729,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1871,Z5582,Z1871,Z1871⟩,⟨(R u117 Z2749 117),(R (R Z6534 u31 31) u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3729,(R Z7479 u110 110),Z3729,Z3729⟩⟩,⟨⟨(R u53 Z1043 53),(R Z5287 u87 87),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z5732 u103 103),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u57 Z2921 57),Z6901,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3882,(R (R Z7723 u28 28) u110 110),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4190 u87 87),(R (R Z7732 u28 28) u64 64),(R u1 Z15 1)⟩,⟨(R u117 Z1067 117),(R Z5292 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2125 121),(R Z5738 u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),(R Z6908 u31 31),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4390,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1330,(R Z5394 u124 124),Z1330,Z1330⟩,⟨Z2356,Z5842,Z2356,Z2356⟩,⟨(R Z3181 u64 64),(R Z7071 u28 28),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),Z4621,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z5493,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2609,Z6245,Z2609,Z2609⟩,⟨Z3538,Z7285,Z3538,Z3538⟩⟩,⟨⟨Z811,(R Z5194 u87 87),Z811,Z811⟩,⟨(R u53 Z1885 53),(R Z5654 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2754 53),(R (R Z6553 u94 94) u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3738,(R Z7490 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4234 u87 87),(R (R Z7762 u64 64) u94 94),(R u65 Z34 65)⟩,⟨Z1136,(R Z5309 u87 87),Z1136,Z1136⟩,⟨(R u42 Z2162 42),Z5790,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u57 Z2948 57),Z6938,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z281,Z4420,Z281,Z281⟩,⟨Z1374,Z5411,Z1374,Z1374⟩,⟨(R u47 Z2413 47),Z5862,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R Z3261 u111 111),(R Z7129 u94 94),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u4 Z561 4),Z4650,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u42 Z1729 42),Z5527,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2671,Z6342,Z2671,Z2671⟩,⟨Z3577,(R (R Z7349 u28 28) u110 110),Z3577,Z3577⟩⟩,⟨⟨(R u86 Z895 86),(R Z5216 u87 87),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1948,Z5679,Z1948,Z1948⟩,⟨Z2806,(R Z6626 u64 64),Z2806,Z2806⟩,⟨Z3783,(R (R Z7596 u64 64) u94 94),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4282,Z7797,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1224 86),Z5335,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2242,Z5809,Z2242,Z2242⟩,⟨(R u57 Z3002 57),(R (R Z6982 u28 28) u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4510,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1444 u124 124),Z5446,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u47 Z2463 47),Z6010,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3341,Z7183,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z633 78),Z4685,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1805,Z5554,Z1805,Z1805⟩,⟨Z2715,(R Z6445 u64 64),Z2715,Z2715⟩,⟨Z3620,(R Z7423 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z958,(R Z5249 u87 87),Z958,Z958⟩,⟨(R u47 Z1995 47),(R Z5695 u124 124),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨Z2865,(R (R Z6698 u64 64) u110 110),Z2865,Z2865⟩,⟨Z3830,(R Z7672 u64 64),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4338,(R Z7833 u110 110),(R u68 Z168 68)⟩,⟨(R u121 Z1279 121),(R Z5368 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2294 u106 106) u124 124),Z5826,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7005 u31 31) u110 110),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4546 u103 103),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1498 u94 94),Z5475,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6118,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3418,(R (R Z7238 u28 28) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z707 15),Z4713,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1838 4),Z5570,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2736 53),(R (R Z6498 u28 28) u31 31),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3691,(R (R Z7452 u64 64) u94 94),Z3691,Z3691⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z5266 u87 87) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2073,(R Z5721 u103 103),Z2073,Z2073⟩,⟨Z2905,(R (R Z6847 u64 64) u94 94),Z2905,Z2905⟩,⟨Z3866,(R (R (R Z7701 u28 28) u31 31) u110 110),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4206 u87 87),(R (R (R Z7737 u31 31) u94 94) u110 110),(R u65 Z22 65)⟩,⟨(R u86 Z1114 86),(R Z5297 u87 87),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u42 Z2137 42),(R Z5742 u103 103),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u121 Z2934 121),Z6915,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4396,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1337 u94 94),Z5398,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u42 Z2365 42),Z5848,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R Z3206 u94 94),Z7088,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u15 Z512 15),Z4626,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1680,Z5497,Z1680,Z1680⟩,⟨Z2634,Z6274,Z2634,Z2634⟩,⟨Z3546,(R Z7296 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z823 1),(R Z5202 u87 87),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 Z1907 117),(R Z5658 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),(R (R Z6566 u64 64) u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3753,(R Z7520 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4242 u87 87) u124 124),(R Z7771 u31 31),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1153 u31 31),(R Z5316 u103 103),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2198,Z5794,Z2198,Z2198⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z6942 u110 110),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4484,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1386,(R Z5416 u124 124),Z1386,Z1386⟩,⟨(R u47 (R u15 Z2417 15) 47),(R Z5867 u124 124),(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨Z3298,(R Z7137 u31 31),Z3298,Z3298⟩⟩,⟨⟨(R u68 Z580 68),Z4660,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1760 u106 106),Z5531,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2679,Z6370,Z2679,Z2679⟩,⟨Z3593,(R (R Z7366 u31 31) u110 110),Z3593,Z3593⟩⟩,⟨⟨(R u86 Z903 86),(R Z5223 u87 87),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1962,Z5683,Z1962,Z1962⟩,⟨(R u53 Z2810 53),(R Z6638 u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3789,(R Z7632 u64 64),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4294,(R Z7807 u64 64),(R u4 Z153 4)⟩,⟨(R u57 Z1242 57),(R Z5352 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,(R Z5814 u124 124),Z2248,Z2248⟩,⟨(R u57 Z3012 57),(R Z6986 u28 28),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4524 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1453,(R Z5451 u124 124),Z1453,Z1453⟩,⟨Z2472,Z6042,Z2472,Z2472⟩,⟨Z3355,(R Z7191 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z651 u79 79),Z4690,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1816 u103 103),Z5558,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2721 53),Z6462,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3642,(R (R Z7434 u28 28) u94 94),Z3642,Z3642⟩⟩,⟨⟨(R Z968 u87 87),(R Z5253 u87 87),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z2033,(R Z5699 u124 124),Z2033,Z2033⟩,⟨(R Z2881 u64 64),(R Z6730 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3835,(R Z7683 u110 110),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4358 u124 124),(R Z7844 u110 110),(R u68 Z172 68)⟩,⟨Z1294,(R Z5372 u103 103),Z1294,Z1294⟩,⟨Z2320,Z5830,Z2320,Z2320⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7018 u110 110),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4592,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1507,Z5479,Z1507,Z1507⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6146,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3488,(R (R Z7248 u31 31) u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z4718,(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u68 Z1854 68),(R Z5574 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2741 117),(R (R Z6517 u28 28) u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3708,(R Z7459 u31 31),Z3708,Z3708⟩⟩,⟨⟨(R u68 Z1013 68),(R Z5280 u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2079 u103 103),(R Z5725 u103 103),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2909,(R (R Z6880 u64 64) u110 110),Z2909,Z2909⟩,⟨Z3875,(R Z7710 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4218 u87 87),(R Z7743 u94 94),(R u65 Z26 65)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z5301 u87 87),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R u42 Z2147 42),(R Z5746 u103 103),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u121 Z2939 121),(R Z6923 u31 31),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z250 u14 14),Z4408,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1341,Z5402,Z1341,Z1341⟩,⟨(R u47 (R u15 Z2405 15) 47),Z5852,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨Z3211,(R (R Z7118 u28 28) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R Z540 u79 79),Z4634,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u65 Z1698 65),Z5505,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2660,Z6302,Z2660,Z2660⟩,⟨Z3563,(R Z7306 u64 64),Z3563,Z3563⟩⟩,⟨⟨Z859,(R Z5206 u87 87),Z859,Z859⟩,⟨Z1924,(R Z5662 u103 103),Z1924,Z1924⟩,⟨(R u117 Z2782 117),(R (R Z6588 u31 31) u110 110),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3761,Z7539,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4248 u87 87),(R (R Z7781 u31 31) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u32 Z1187 32),Z5323,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2224,Z5798,Z2224,Z2224⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z6958 u64 64),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨Z334,Z4493,Z334,Z334⟩,⟨Z1391,Z5424,Z1391,Z1391⟩,⟨(R u47 (R u15 Z2421 15) 47),Z5871,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨(R Z3314 u96 96),(R (R Z7144 u31 31) u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u68 Z587 68),Z4668,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1764 u106 106),(R Z5536 u103 103),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2684,(R Z6398 u64 64),Z2684,Z2684⟩,⟨Z3601,(R Z7397 u64 64),Z3601,Z3601⟩⟩,⟨⟨Z917,(R Z5228 u87 87),Z917,Z917⟩,⟨Z1973,Z5687,Z1973,Z1973⟩,⟨(R u53 Z2820 53),(R Z6658 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3805,(R (R Z7639 u28 28) u110 110),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4306,(R Z7819 u110 110),(R u68 Z160 68)⟩,⟨Z1256,Z5359,Z1256,Z1256⟩,⟨Z2267,Z5818,Z2267,Z2267⟩,⟨(R u121 Z3036 121),(R (R Z6991 u28 28) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4537 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1470 u31 31),(R Z5456 u103 103),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2499,Z6078,Z2499,Z2499⟩,⟨Z3373,Z7197,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z689 78),(R Z4700 u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u4 Z1825 4),Z5562,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),(R Z6479 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3671,(R Z7439 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R u4 Z976 4),(R Z5257 u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2046,Z5704,Z2046,Z2046⟩,⟨Z2893,(R Z6792 u64 64),Z2893,Z2893⟩,⟨Z3841,(R (R Z7689 u28 28) u94 94),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4368,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1311 u28 28),Z5386,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R (R Z2345 u110 110) u111 111),Z5834,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7025,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4600,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5484,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2576,(R Z6166 u64 64),Z2576,Z2576⟩,⟨Z3495,(R Z7259 u31 31),Z3495,Z3495⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z4726 u124 124),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u68 Z1862 68),Z5579,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2745 117),(R (R Z6530 u28 28) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3716,Z7474,Z3716,Z3716⟩⟩,⟨⟨(R u53 Z1038 53),(R Z5284 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2083,(R (R Z5729 u103 103) u124 124),Z2083,Z2083⟩,⟨(R u57 Z2917 57),(R Z6890 u28 28),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3879,(R Z7718 u28 28),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4224 u87 87),(R Z7754 u94 94),(R u65 Z30 65)⟩,⟨(R (R u86 Z1128 86) u94 94),(R Z5305 u87 87),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R u42 Z2154 42),(R (R Z5750 u103 103) u124 124),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u121 Z2944 121),Z6934,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z263 78),Z4416,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1367 u31 31),Z5407,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u47 Z2409 47),Z5858,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3255,(R Z7123 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u4 Z548 4),(R Z4640 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1712,Z5523,Z1712,Z1712⟩,⟨Z2665,Z6322,Z2665,Z2665⟩,⟨Z3570,(R Z7342 u64 64),Z3570,Z3570⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z5211 u87 87) u103 103),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1939,Z5675,Z1939,Z1939⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6606,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,⟨Z3776,(R Z7583 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4258,(R (R Z7790 u31 31) u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u32 Z1200 32),(R Z5329 u103 103),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2238 u111 111),Z5802,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6971 u28 28),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u4 Z341 4),Z4500,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1423,Z5429,Z1423,Z1423⟩,⟨(R u47 Z2456 47),Z5966,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3325,(R (R Z7169 u64 64) u110 110),Z3325,Z3325⟩⟩,⟨⟨Z599,Z4678,Z599,Z599⟩,⟨Z1788,(R Z5540 u103 103),Z1788,Z1788⟩,⟨Z2704,Z6426,Z2704,Z2704⟩,⟨Z3615,Z7409,Z3615,Z3615⟩⟩,⟨⟨Z940,(R (R Z5232 u87 87) u124 124),Z940,Z940⟩,⟨(R u47 Z1982 47),Z5691,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2834 117),Z6682,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3826,(R (R Z7656 u31 31) u110 110),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4314,Z7825,(R u68 Z164 68)⟩,⟨(R u121 Z1271 121),(R Z5364 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2290 u106 106),Z5822,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3040 121),(R (R Z7000 u64 64) u94 94),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4541 u103 103) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1485,(R Z5462 u103 103),Z1485,Z1485⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z6098 u64 64),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3380,(R Z7226 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4707,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u4 Z1833 4),Z5566,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2731 53),(R (R Z6493 u28 28) u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3680,(R (R Z7444 u31 31) u94 94),Z3680,Z3680⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z5262 u87 87) u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2067,(R Z5717 u103 103),Z2067,Z2067⟩,⟨Z2901,(R Z6834 u28 28),Z2901,Z2901⟩,⟨Z3860,(R (R Z7695 u28 28) u94 94),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z187 1),(R Z4379 u103 103),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1316,Z5390,Z1316,Z1316⟩,⟨Z2350,Z5838,Z2350,Z2350⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7036 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4612 u124 124),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z5488,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2601,Z6214,Z2601,Z2601⟩,⟨Z3505,(R Z7274 u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4730,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u53 Z1874 53),Z5583,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2750 117),(R (R Z6535 u31 31) u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3732,(R Z7482 u64 64),Z3732,Z3732⟩⟩,⟨⟨(R Z1044 u22 22),(R Z5288 u87 87),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z5734 u103 103),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u57 Z2922 57),Z6902,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3883,(R Z7725 u28 28),Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36593 ok36593)
