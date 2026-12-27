import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s30695 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473789) (lf 120958090969136) (lf 155653)) (node (lf 11879653543) (lf 123159127523406) (lf 11879653543) (lf 11879653543)) (node (lf 114912858300559) (lf 1022438072430329888) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510992432) (lf 6493974571253223391252) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11476770955) (lf 112159246352438) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 1080981565829988406) (lf 1466419) (lf 1466419)) (node (lf 12618104419007622332438) (lf 78074720927756) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2039929) (lf 7010483406417541988374) (lf 2039929) (lf 2039929))) (node (node (lf 10182981044251920580612) (lf 1080981567373705302) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 17114325179) (lf 8486511192379956658252) (lf 17114325179) (lf 17114325179)) (node (lf 1843297) (lf 8117414146134136815628) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 8117396139432208695322) (lf 3293463) (lf 3293463))) (node (node (lf 10478164998020239884300) (lf 9150422825756193669166) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 7047094345) (lf 9298276032309361573990) (lf 7047094345) (lf 7047094345)) (node (lf 1117020816129196200) (lf 7010483402019495477262) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3260753) (lf 108862389141536) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1597587) (lf 95666571755566) (lf 8560172059089269456956) (lf 1597587)) (node (lf 11745452171) (lf 138552827412566) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192781) (lf 1022418282294476848) (lf 62128917192781) (lf 62128917192781)) (node (lf 974965) (lf 6936768486617095995412) (lf 974965) (lf 974965))) (node (node (lf 3154255887) (lf 139646903238710) (lf 3154255887) (lf 3154255887)) (node (lf 1515577) (lf 8265060181606887161914) (lf 1515577) (lf 1515577)) (node (lf 103972048106303450790821912) (lf 6936651388628737638412) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 9187586568371679461560) (lf 7010555464011580047382) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1253401) (lf 126452897726564) (lf 1253401) (lf 1253401)) (node (lf 104466222612640) (lf 8855401038958056620110) (lf 104466222612640) (lf 104466222612640)) (node (lf 123709890961617) (lf 8117459182130410602508) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440941) (lf 7674737332057157451802) (lf 3440941) (lf 3440941))) (node (node (lf 1318945) (lf 1144009971320127534) (lf 1318945) (lf 1318945)) (node (lf 5302214723) (lf 15234859020) (lf 5302214723) (lf 5302214723)) (node (lf 1958115) (lf 91268994875406) (lf 1958115) (lf 1958115)) (node (lf 3293529) (lf 6936804524210208047140) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1171591) (lf 12483354682) (lf 8560226103384309628990) (lf 1171591)) (node (lf 34637904994319) (lf 139653412798566) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085556881) (lf 972881979761164350) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023603) (lf 7231979442191768993812) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 1035940073541779532) (lf 2214731789) (lf 2214731789)) (node (lf 105016045559979) (lf 8265105217603160948794) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810587) (lf 6493974566855176880140) (lf 1810587) (lf 1810587)) (node (lf 139104597278908) (lf 108861718052886) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 12416393365) (lf 1144050653854679160) (lf 12416393365) (lf 12416393365)) (node (lf 97926681115941660810297348) (lf 1144037459110920276) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273252903) (lf 7305577264003856629774) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211577) (lf 6494001599448057430048) (lf 3211577) (lf 3211577))) (node (node (lf 10773348921001831055364) (lf 688182) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100344827885064449117683724) (lf 1022435872601735188) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1024109) (lf 104463134605326) (lf 1024109) (lf 1024109)) (node (lf 3506535) (lf 7231952430489609371686) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1384583) (lf 15435874309) (lf 8117540278809540624454) (lf 1384583)) (node (lf 7010555477762724118670) (lf 1035940071326974006) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972369429) (lf 1044959922616074328) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147495) (lf 5903651740395191353366) (lf 8121147495) (lf 8121147495))) (node (node (lf 7674638256168252850316) (lf 117656804573268) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107771) (lf 8486430127586663841868) (lf 8389107771) (lf 8389107771)) (node (lf 15101305037) (lf 7231871351402665394188) (lf 15101305037) (lf 15101305037)) (node (lf 3482023) (lf 8117288053041151606810) (lf 3482023) (lf 3482023))) (node (node (lf 4093861909) (lf 837765192095285294) (lf 4093861909) (lf 4093861909)) (node (lf 127008023044291) (lf 9371954913417183887446) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498665) (lf 82472901722126) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211591) (lf 101165807632416) (lf 3211591) (lf 3211591))) (node (node (lf 8486285992611741450374) (lf 131953878499386) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854109071898132676) (lf 1022420479841370138) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449731119) (lf 7010438369321756573716) (lf 7449731119) (lf 7449731119)) (node (lf 3359091) (lf 118758396592166) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 7674728341350577111096) (lf 1138821)) (node (lf 12416524453) (lf 136353267253326) (lf 12416524453) (lf 12416524453)) (node (lf 14027448463) (lf 1022421580024102948) (lf 14027448463) (lf 14027448463)) (node (lf 132507192074417) (lf 7231844334202947633172) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13624270987) (lf 8926167094) (lf 13624270987) (lf 13624270987)) (node (lf 102266595197074) (lf 1035951066443415606) (lf 102266595197074) (lf 102266595197074)) (node (lf 14564384919) (lf 6124985642184786214924) (lf 14564384919) (lf 14564384919)) (node (lf 13872496543863466164280) (lf 7969714098252183502870) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10201768068) (lf 1144031961552699397) (lf 10201768068) (lf 10201768068)) (node (lf 12819341497) (lf 1117004865827799116) (lf 12819341497) (lf 12819341497)) (node (lf 53332287299617) (lf 7674701295563557027852) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490077) (lf 8117414153830718210074) (lf 3490077) (lf 3490077))) (node (node (lf 2214780943) (lf 8265060175009817395246) (lf 2214780943) (lf 2214780943)) (node (lf 14564270279) (lf 1022401787203895308) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 8117288046444081840142) (lf 893027) (lf 893027)) (node (lf 3473749) (lf 8117540257918819696672) (lf 3473749) (lf 3473749)))) (node (node (node (lf 172037) (lf 963865983540641797) (lf 8117504244514963456060) (lf 172037)) (node (lf 3288686629) (lf 131956428636256) (lf 3288686629) (lf 3288686629)) (node (lf 101553901283135817486237712) (lf 1022425978875985968) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1007735) (lf 6936804515414115024916) (lf 1007735) (lf 1007735))) (node (node (lf 113811198713999) (lf 963872583764852794) (lf 113811198713999) (lf 113811198713999)) (node (lf 1405189058262794264) (lf 9298077849736501100602) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 136903762043081) (lf 5903651734897633214476) (lf 136903762043081) (lf 136903762043081)) (node (lf 1040507) (lf 101165136543766) (lf 1040507) (lf 1040507))) (node (node (lf 5972893719) (lf 138547391594596) (lf 5972893719) (lf 5972893719)) (node (lf 1597507) (lf 8855446074954330406990) (lf 1597507) (lf 1597507)) (node (lf 1013430876934635680) (lf 114358605185036) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3408175) (lf 8117504225823265783834) (lf 3408175) (lf 3408175))) (node (node (lf 6509830169) (lf 9298122879135705120814) (lf 6509830169) (lf 6509830169)) (node (lf 1679563) (lf 1022405085873045518) (lf 1679563) (lf 1679563)) (node (lf 1859755) (lf 7674638246268285353998) (lf 1859755) (lf 1859755)) (node (lf 3473761) (lf 7674701308757696561188) (lf 3473761) (lf 3473761)))) (node (node (node (lf 139269) (lf 13825515598) (lf 118760007204926) (lf 139269)) (node (lf 91277957943850287122169870) (lf 138555109113976) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8855446076609906966728) (lf 15235317828) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1108019663920054450) (lf 8560145015501272629268) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5436088337) (lf 1144026464598868044) (lf 5436088337) (lf 5436088337)) (node (lf 103916399583387) (lf 1008908577824047162) (lf 103916399583387) (lf 103916399583387)) (node (lf 120960373571738) (lf 7231844329804901122060) (lf 120960373571738) (lf 120960373571738)) (node (lf 1720444884832141422) (lf 118757322850326) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14564139161) (lf 102266258800686) (lf 14564139161) (lf 14564139161)) (node (lf 112163609419908) (lf 1080990361923141716) (lf 112163609419908) (lf 112163609419908)) (node (lf 108203214782563297027211302) (lf 5682272792713718054926) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391803) (lf 7674593220167616217120) (lf 3391803) (lf 3391803))) (node (node (lf 11275640964) (lf 15435874358) (lf 11275640964) (lf 11275640964)) (node (lf 114912724082829) (lf 1022401787874983958) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484301) (lf 7969885230639977381902) (lf 16980484301) (lf 16980484301)) (node (lf 3391851) (lf 8117414160427787976742) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1384581) (lf 16107217008) (lf 8560262142076933308496) (lf 1384581)) (node (lf 8781505959783715618958) (lf 963883575726948406) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132995510293) (lf 14764761180) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523800663) (lf 6936669408524805292054) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094675) (lf 126452897726548) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 1008918473160163404) (lf 1564735) (lf 1564735)) (node (lf 138553499295948) (lf 7674638245168773726220) (lf 138553499295948) (lf 138553499295948)) (node (lf 3178761) (lf 6789149501329412243482) (lf 3178761) (lf 3178761))) (node (node (lf 6241624091) (lf 1008901980485500974) (lf 6241624091) (lf 6241624091)) (node (lf 8486466154191170060422) (lf 1035951066443448416) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738601) (lf 6789095451536813932558) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391821) (lf 103364830920736) (lf 3391821) (lf 3391821))) (node (node (lf 1384489) (lf 113263388508236) (lf 1384489) (lf 1384489)) (node (lf 8707854107422429315212) (lf 1022438072027676698) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194287) (lf 6125012668180596998164) (lf 16175194287) (lf 16175194287)) (node (lf 3506547) (lf 101166881374256) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 7231979464182001549372) (lf 1138823)) (node (lf 15637881001) (lf 819284) (lf 15637881001) (lf 15637881001)) (node (lf 13893165199) (lf 1022413883576811558) (lf 13893165199) (lf 13893165199)) (node (lf 132507057660081) (lf 8117288049742616723476) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1155085) (lf 9060515894) (lf 1155085) (lf 1155085)) (node (lf 34638441930775) (lf 136347495727158) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076770979996205891734) (lf 7010429357724455305228) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775325369) (lf 6125057705276382412822) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5838921751) (lf 1035951068658057312) (lf 5838921751) (lf 5838921751)) (node (lf 12819308705) (lf 9298194953222417596492) (lf 12819308705) (lf 12819308705)) (node (lf 1585320401054597152) (lf 104463000387596) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490079) (lf 7305766421785276301338) (lf 3490079) (lf 3490079))) (node (node (lf 4228079639) (lf 8855364992568851546158) (lf 4228079639) (lf 4228079639)) (node (lf 15638012101) (lf 1022418279878557708) (lf 15638012101) (lf 15638012101)) (node (lf 909387) (lf 7010501416418004992014) (lf 909387) (lf 909387)) (node (lf 3424599) (lf 120957017227296) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1220741) (lf 1116988374160179246) (lf 120958896275516) (lf 1220741)) (node (lf 4094042125) (lf 15435874404) (lf 4094042125) (lf 4094042125)) (node (lf 123709085573321) (lf 1044931878828441648) (lf 123709085573321) (lf 123709085573321)) (node (lf 679987) (lf 8117396136133673811988) (lf 679987) (lf 679987))) (node (node (lf 7600842263877932630150) (lf 1135009369739460666) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1531963) (lf 927843784531230778) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570696) (lf 6936669403027247153164) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 14020088513050675347516) (lf 103364159832086) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825475609) (lf 1117019160485757030) (lf 3825475609) (lf 3825475609)) (node (lf 14161584323) (lf 9298194954321929224270) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 127552744914956) (lf 1859779) (lf 1859779)) (node (lf 3522863) (lf 120956614574106) (lf 3522863) (lf 3522863))) (node (node (lf 123156108083344) (lf 9371954891426951331886) (lf 123156108083344) (lf 123156108083344)) (node (lf 1663115) (lf 15234875406) (lf 1663115) (lf 1663115)) (node (lf 7584194661) (lf 7305757407988951777294) (lf 7584194661) (lf 7584194661)) (node (lf 3391845) (lf 118758262374436) (lf 3391845) (lf 3391845)))) (node (node (node (lf 204817) (lf 14362402902) (lf 108864805060676) (lf 204817)) (node (lf 97318524510351) (lf 1008908577555300406) (lf 97318524510351) (lf 97318524510351)) (node (lf 8855446076609906933904) (lf 1044959921408114758) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8121131093) (lf 8117459186528457113620) (lf 8121131093) (lf 8121131093))) (node (node (lf 11879456911) (lf 113256409186309) (lf 11879456911) (lf 11879456911)) (node (lf 855787295844221098) (lf 9371954898024021098554) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510321749) (lf 8117288045344570212364) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902529086) (lf 6493974574551758274586) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12550627475) (lf 117659421818926) (lf 12550627475) (lf 12550627475)) (node (lf 56630687948871) (lf 1135039055815114836) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805324288167) (lf 6936651389728249266190) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522875) (lf 6789194540624220913696) (lf 3522875) (lf 3522875))) (node (node (lf 56628003266595) (lf 17046683702) (lf 56628003266595) (lf 56628003266595)) (node (lf 114912724033677) (lf 1022431474689376278) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523751535) (lf 8117540248023215046670) (lf 8523751535) (lf 8523751535)) (node (lf 3285391) (lf 8117423167627042734118) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1646737) (lf 16912449541) (lf 120960775323736) (lf 1646737)) (node (lf 7583703087) (lf 1117005965339246646) (lf 7583703087) (lf 7583703087)) (node (lf 102762974726246480931749908) (lf 5903597691702104670220) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986667575) (lf 7969687076654419230742) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 138546787287045) (lf 12013723795) (lf 12013723795)) (node (lf 4228341807) (lf 1117004865827668044) (lf 4228341807) (lf 4228341807)) (node (lf 15101255887) (lf 7010591487311040937996) (lf 15101255887) (lf 15101255887)) (node (lf 3293449) (lf 7010555466210603302938) (lf 3293449) (lf 3293449))) (node (node (lf 4093911053) (lf 1135002771930923054) (lf 4093911053) (lf 4093911053)) (node (lf 4899528773) (lf 8855473106447699329120) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404841) (lf 7674539167076483022862) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359055) (lf 8117423164328507850784) (lf 3359055) (lf 3359055))) (node (node (lf 7046766631) (lf 13691027532) (lf 7046766631) (lf 7046766631)) (node (lf 44535523139599) (lf 1022408385615937568) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114718415) (lf 7010456383720266088468) (lf 17114718415) (lf 17114718415)) (node (lf 3424633) (lf 104465416306736) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204363) (lf 139647037456389) (lf 8560145037491505184828) (lf 1204363)) (node (lf 483371) (lf 17046683732) (lf 483371) (lf 483371)) (node (lf 53331750412365) (lf 1022435873809694758) (lf 53331750412365) (lf 53331750412365)) (node (lf 8892402629997261095088) (lf 90169885884436) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 918813498284261508) (lf 136348368306230) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34638307581975) (lf 1135039055815114806) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 8559955859918876213260) (lf 53332287348809) (lf 53332287348809)) (node (lf 136904835801273) (lf 7969741119849947774998) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 963853893275631750) (lf 1135030259721961479) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12685025441) (lf 1008919572671791182) (lf 12685025441) (lf 12685025441)) (node (lf 15101304993) (lf 8560172032700990390284) (lf 15101304993) (lf 15101304993)) (node (lf 3309861) (lf 8560145018799807512602) (lf 3309861) (lf 3309861))) (node (node (lf 1288063580436119574) (lf 1035923578652622894) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 1663051) (lf 1022431474018287628) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 7305658328797149446158) (lf 1958125) (lf 1958125)) (node (lf 3178841) (lf 7010510435711887654948) (lf 3178841) (lf 3178841)))) (node (node (node (lf 122887) (lf 1089590) (lf 8117450202418946539582) (lf 122887)) (node (lf 1433647) (lf 17046683748) (lf 1433647) (lf 1433647)) (node (lf 132505178595473) (lf 15235219512) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007251) (lf 7969840197942238478356) (lf 2007251) (lf 2007251))) (node (node (lf 1140973581) (lf 963882479503720524) (lf 1140973581) (lf 1140973581)) (node (lf 94905178124558541550600218) (lf 963872580610719802) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9150593986187843141784) (lf 8117261023746805940236) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 139104664395965) (lf 8560145016600784257046) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10805780631) (lf 1135039055815114757) (lf 10805780631) (lf 10805780631)) (node (lf 1613893) (lf 123152013983828) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 6124985643284297842702) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408183) (lf 6789140497428692369440) (lf 3408183) (lf 3408183))) (node (node (lf 11476983971) (lf 9372026949020989390894) (lf 11476983971) (lf 11476983971)) (node (lf 51132727140365) (lf 1022418280415428628) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389501029) (lf 7674701296663068655630) (lf 8389501029) (lf 8389501029)) (node (lf 3359079) (lf 8117360117232259432486) (lf 3359079) (lf 3359079)))) (node (node (node (lf 79791760605869320014184452) (lf 819205) (lf 120959433146436) (lf 79791760605869320014184452)) (node (lf 131403519221903) (lf 927853678659469366) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 1044959922079203408) (lf 14430134419) (lf 14430134419)) (node (lf 16980582645) (lf 8117540251321749930004) (lf 16980582645) (lf 16980582645))) (node (node (lf 14026940557) (lf 1135020364855738446) (lf 14026940557) (lf 14026940557)) (node (lf 855786745484361882) (lf 9372026955618059157562) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725718556749) (lf 7231862344203410636812) (lf 68725718556749) (lf 68725718556749)) (node (lf 3162371) (lf 7231844337501482516506) (lf 3162371) (lf 3162371))) (node (node (lf 2214813709) (lf 131953073193006) (lf 2214813709) (lf 2214813709)) (node (lf 127007486189767) (lf 1008923970986836054) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870067985174806694) (lf 7674521152677973508110) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195205) (lf 8117360113933724549152) (lf 3195205) (lf 3195205))) (node (node (lf 127004935774371) (lf 117660227125306) (lf 127004935774371) (lf 127004935774371)) (node (lf 130306960629957) (lf 15234940950) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449927759) (lf 5682272796012252938260) (lf 7449927759) (lf 7449927759)) (node (lf 3457393) (lf 7969885243834116915238) (lf 3457393) (lf 3457393)))) (node (node (node (lf 7379454317793767374980) (lf 17046741118) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16174686383) (lf 131948912214070) (lf 16174686383) (lf 16174686383)) (node (lf 48934106488855) (lf 7010402336126691033100) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783975) (lf 6125039690877872898070) (lf 17114783975) (lf 17114783975))) (node (node (lf 7748434236364146507923) (lf 139646903238740) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216672815) (lf 8486466156383682871372) (lf 69823216672815) (lf 69823216672815)) (node (lf 2089175) (lf 101164465455116) (lf 2089175) (lf 2089175)) (node (lf 3277077) (lf 96767358402586) (lf 3277077) (lf 3277077))) (node (node (lf 6241296397) (lf 7896044228741662457902) (lf 6241296397) (lf 6241296397)) (node (lf 5436416069) (lf 9372026976508780085344) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803241) (lf 6125039686479826386958) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490127) (lf 8117450185926272122912) (lf 3490127) (lf 3490127))) (node (node (lf 3825606697) (lf 138552156323916) (lf 3825606697) (lf 3825606697)) (node (lf 12322920481182758551566) (lf 1022424878290599968) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129856913489) (lf 8559982885914686996500) (lf 62129856913489) (lf 62129856913489)) (node (lf 3375485) (lf 108863462883376) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 548869) (lf 3506557) (lf 7010609525898806263864) (lf 548869)) (node (lf 12416524455) (lf 13825245262) (lf 12416524455) (lf 12416524455)) (node (lf 14027448519) (lf 1044959918857977888) (lf 14027448519) (lf 14027448519)) (node (lf 111225344864161882050265136) (lf 6789122476433113088020) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 13624254603) (lf 113258623778870) (lf 13624254603) (lf 13624254603)) (node (lf 3959873587) (lf 1117010363385823286) (lf 3959873587) (lf 3959873587)) (node (lf 14564384979) (lf 5682263784414951669772) (lf 14564384979) (lf 14564384979)) (node (lf 66528305946681) (lf 7231844335302459260950) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 83572884127876) (lf 1117010364258517078) (lf 83572884127876) (lf 83572884127876)) (node (lf 17114325167) (lf 9298167931624653324364) (lf 17114325167) (lf 17114325167)) (node (lf 53332555800657) (lf 8560136003903971360780) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326231) (lf 101165404979226) (lf 3326231) (lf 3326231))) (node (node (lf 2214813719) (lf 9297996778346138517550) (lf 2214813719) (lf 2214813719)) (node (lf 7047159881) (lf 1022395190134030348) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052579047833768) (lf 7231844330904412749838) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3342673) (lf 7969930276531855818784) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597603) (lf 837765197262700590) (lf 107764756545596) (lf 1597603)) (node (lf 12550758563) (lf 139652339056726) (lf 12550758563) (lf 12550758563)) (node (lf 53331750395921) (lf 1022420481317765168) (lf 53331750395921) (lf 53331750395921)) (node (lf 958563) (lf 7010555462912068419604) (lf 958563) (lf 958563))) (node (node (lf 3154239499) (lf 139647037456438) (lf 3154239499) (lf 3154239499)) (node (lf 1405154423445192728) (lf 918836585276473402) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 103972048137830297584074776) (lf 7010438364923710062604) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1121531562716496056) (lf 96767089967126) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1677910037) (lf 131950321729636) (lf 1677910037) (lf 1677910037)) (node (lf 104466222547104) (lf 9298122896727891165262) (lf 104466222547104) (lf 104466222547104)) (node (lf 123709890961569) (lf 108861046964236) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457325) (lf 8117459189826991996954) (lf 3457325) (lf 3457325))) (node (node (lf 270361) (lf 8265105211006091182126) (lf 270361) (lf 270361)) (node (lf 5302214667) (lf 1022398488803180558) (lf 5302214667) (lf 5302214667)) (node (lf 1958091) (lf 6936768483318561112078) (lf 1958091) (lf 1958091)) (node (lf 3318163) (lf 7010609514903689986084) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1237127) (lf 13690830853) (lf 114361960628286) (lf 1237127)) (node (lf 34637770711055) (lf 136355548954736) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178579089) (lf 990896378270679102) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859795) (lf 7674701299961603538964) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 1080976069815566412) (lf 3288473613) (lf 3288473613)) (node (lf 105016045559963) (lf 963872581550260282) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832787611) (lf 6789122472035066576908) (lf 14832787611) (lf 14832787611)) (node (lf 139104060407996) (lf 8117504223624242528278) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 14563877013) (lf 1144052852273938437) (lf 14563877013) (lf 14563877013)) (node (lf 918844288368394372) (lf 126450683117652) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798918) (lf 7969660050658608447502) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277113) (lf 6789149504627947126816) (lf 3277113) (lf 3277113))) (node (node (lf 92370051022980) (lf 14362001462) (lf 92370051022980) (lf 92370051022980)) (node (lf 100344827939109294114947084) (lf 1022438071625023508) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 893005) (lf 8117450176030667472910) (lf 893005) (lf 893005)) (node (lf 3539303) (lf 8560118003799113007142) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1646727) (lf 15436128358) (lf 118760544075846) (lf 1646727)) (node (lf 8781505959783715651750) (lf 1117004865827602486) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51133264076869) (lf 14496325720) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147479) (lf 6125012669280108625942) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 123154228576340) (lf 1204243) (lf 1204243)) (node (lf 1024061) (lf 9150512914241415659596) (lf 1024061) (lf 1024061)) (node (lf 16980386013) (lf 6936768482219049484300) (lf 16980386013) (lf 16980386013)) (node (lf 3514795) (lf 87971265249306) (lf 3514795) (lf 3514795))) (node (node (lf 6241345557) (lf 918829986595913774) (lf 6241345557) (lf 6241345557)) (node (lf 127008023109831) (lf 1035945568885309526) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 5903651735997144842254) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260743) (lf 7010609512704666730528) (lf 3260743) (lf 3260743))) (node (node (lf 1035920284480454790) (lf 136351925076026) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8117504253868195217548) (lf 1022425977399590938) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194343) (lf 7969669061156398088212) (lf 16175194343) (lf 16175194343)) (node (lf 3391859) (lf 120957419880486) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 114361557975096) (lf 1204357)) (node (lf 15637749925) (lf 138552290541646) (lf 15637749925) (lf 15637749925)) (node (lf 13893198023) (lf 1022425978070679588) (lf 13893198023) (lf 13893198023)) (node (lf 132507191877809) (lf 7305631310497920057364) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11476885643) (lf 9060384822) (lf 11476885643) (lf 11476885643)) (node (lf 34638441930803) (lf 1080987063388209206) (lf 34638441930803) (lf 34638441930803)) (node (lf 14430134423) (lf 6493920523659648335884) (lf 14430134423) (lf 14430134423)) (node (lf 13872496543863466033208) (lf 8117288050842128351254) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1237015) (lf 1144031962157006934) (lf 1237015) (lf 1237015)) (node (lf 12819341489) (lf 1144026463994675276) (lf 12819341489) (lf 12819341489)) (node (lf 1585320401323098192) (lf 7969849200743446724620) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522845) (lf 8560136011600552755226) (lf 3522845) (lf 3522845))) (node (node (lf 4228128791) (lf 918829988206706734) (lf 4228128791) (lf 4228128791)) (node (lf 15638012103) (lf 1022405085738827788) (lf 15638012103) (lf 15638012103)) (node (lf 893003) (lf 8560009904213916385294) (lf 893003) (lf 893003)) (node (lf 3490133) (lf 8560262115688654241824) (lf 3490133) (lf 3490133)))) (node (node (node (lf 303109) (lf 963865986829303854) (lf 114361826410556) (lf 303109)) (node (lf 2885984269) (lf 136354475212896) (lf 2885984269) (lf 2885984269)) (node (lf 101553901350691461298454544) (lf 1022431476434206768) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974931) (lf 7010591491709087449108) (lf 974931) (lf 974931))) (node (node (lf 113811198697611) (lf 102261292744711) (lf 113811198697611) (lf 113811198697611)) (node (lf 16711622825) (lf 9371864826031473524794) (lf 16711622825) (lf 16711622825)) (node (lf 136903762043033) (lf 6125012663782550487052) (lf 136903762043033) (lf 136903762043033)) (node (lf 1007675) (lf 7010609507207108591638) (lf 1007675) (lf 1007675))) (node (node (lf 2214797333) (lf 138547525812324) (lf 2214797333) (lf 2214797333)) (node (lf 4765294659) (lf 9298167932724164952142) (lf 4765294659) (lf 4765294659)) (node (lf 827491) (lf 8117540246923703418892) (lf 827491) (lf 827491)) (node (lf 3440943) (lf 114359544709146) (lf 3440943) (lf 3440943))) (node (node (lf 6509830161) (lf 1008901980754280494) (lf 6509830161) (lf 6509830161)) (node (lf 13758980235) (lf 1022413881966198798) (lf 13758980235) (lf 13758980235)) (node (lf 1663147) (lf 8117360104038119899150) (lf 1663147) (lf 1663147)) (node (lf 3490145) (lf 8560145024297365651492) (lf 3490145) (lf 3490145)))) (node (node (node (lf 204805) (lf 688133) (lf 120959030493246) (lf 204805)) (node (lf 91277957943850287122137102) (lf 139654620758136) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8265082710607389065360) (lf 1022431477910601798) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007157) (lf 104463537258516) (lf 2007157) (lf 2007157))) (node (node (lf 5436219409) (lf 113258758045774) (lf 5436219409) (lf 5436219409)) (node (lf 105015911276715) (lf 8486511182484352008250) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810525) (lf 7305631306099873546252) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529086) (lf 120956346138646) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7969822190145161576596) (lf 112161863598126) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1630279) (lf 1117019159478976596) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 5903633721598635327502) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440955) (lf 7969741125347505913888) (lf 3440955) (lf 3440955))) (node (node (lf 1368103) (lf 16107044918) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 1022405086409916438) (lf 112713566560397) (lf 112713566560397)) (node (lf 138554573168844) (lf 108861181181966) (lf 138554573168844) (lf 138554573168844)) (node (lf 3457387) (lf 103365233573926) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1646725) (lf 16643981317) (lf 118761215164496) (lf 1646725)) (node (lf 8781505959233624260750) (lf 1008919572671742006) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400632900) (lf 15235514460) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800631) (lf 7010456384819777716246) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 131950455947348) (lf 12013707411) (lf 12013707411)) (node (lf 34638576148527) (lf 112156897607756) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843415) (lf 8117360102938608271372) (lf 1843415) (lf 1843415)) (node (lf 3211529) (lf 7010510430214329516058) (lf 3211529) (lf 3211529))) (node (node (lf 2214764557) (lf 95664222945326) (lf 2214764557) (lf 2214764557)) (node (lf 8486466157489772093574) (lf 1080987063388242016) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108807751488355205353373736) (lf 7010456380421731205134) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440973) (lf 7231979448788838760480) (lf 3440973) (lf 3440973))) (node (node (lf 2751782949) (lf 13690896460) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898083468) (lf 1044959918455324698) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718439) (lf 6493947549655459119124) (lf 17114718439) (lf 17114718439)) (node (lf 3252619) (lf 7010609521500759752752) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 7674701321951836094524) (lf 1204359)) (node (lf 8560118009301034123428) (lf 15435874388) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16040714383) (lf 1022418281623388198) (lf 16040714383) (lf 16040714383)) (node (lf 132506789224625) (lf 8560009907512451268628) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5167521805) (lf 126452763508790) (lf 5167521805) (lf 5167521805)) (node (lf 31339772698647) (lf 138546787418166) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 7674512144379207122956) (lf 1777753) (lf 1777753)) (node (lf 136905641238745) (lf 6936714444521079078934) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 84023517546404981246148614) (lf 1080987064931844192) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819243169) (lf 9298276018015710412876) (lf 12819243169) (lf 12819243169)) (node (lf 12986944727638820388896) (lf 7674728317161321299980) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522847) (lf 7674701303260138422298) (lf 3522847) (lf 3522847))) (node (node (lf 4228079631) (lf 963865983540953134) (lf 4228079631) (lf 4228079631)) (node (lf 14564335817) (lf 1022420478901846028) (lf 14564335817) (lf 14564335817)) (node (lf 811051) (lf 90169483231246) (lf 811051) (lf 811051)) (node (lf 3473751) (lf 127554087092256) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1351813) (lf 1135002771930857477) (lf 127555966140476) (lf 1351813)) (node (lf 4093943821) (lf 16107044964) (lf 4093943821) (lf 4093943821)) (node (lf 132505178595529) (lf 15235153968) (lf 132505178595529) (lf 132505178595529)) (node (lf 111830139851395718072385586) (lf 101165002326036) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 927837190414786694) (lf 1144016568860000314) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 34638710399003) (lf 8855364999165921312826) (lf 34638710399003) (lf 34638710399003)) (node (lf 1008925627905540248) (lf 7010456379322219577356) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020088513050675216444) (lf 7674701301061115166742) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5972959257) (lf 1135033558995271782) (lf 5972959257) (lf 5972959257)) (node (lf 13624729795) (lf 1008923970718318676) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 5534689832924518449166) (lf 1859747) (lf 1859747)) (node (lf 3244337) (lf 127553684439066) (lf 3244337) (lf 3244337))) (node (node (lf 2617548835) (lf 1135002771931299886) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 1022401787740766228) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 8117414147233648443406) (lf 8389533805) (lf 8389533805)) (node (lf 3424613) (lf 120957285662756) (lf 3424613) (lf 3424613)))) (node (node (node (lf 598033) (lf 15033171973) (lf 8117504248913009967172) (lf 598033)) (node (lf 105015240155303) (lf 102261292744758) (lf 105015240155303) (lf 105015240155303)) (node (lf 8855446076609772716176) (lf 15235334214) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8389566565) (lf 108861583835156) (lf 8389566565) (lf 8389566565))) (node (node (lf 14026940559) (lf 113258758176846) (lf 14026940559) (lf 14026940559)) (node (lf 855787295844221082) (lf 1080966172667314234) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 68725987057741) (lf 87970325725196) (lf 68725987057741) (lf 68725987057741)) (node (lf 17114783935) (lf 6789122479731647971354) (lf 17114783935) (lf 17114783935))) (node (node (lf 12550627467) (lf 123156980039726) (lf 12550627467) (lf 12550627467)) (node (lf 98530627489893313900199942) (lf 1144046255204073556) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608413863) (lf 7010438366023221690382) (lf 128108608413863) (lf 128108608413863)) (node (lf 3350935) (lf 7010555469509138186272) (lf 3350935) (lf 3350935))) (node (node (lf 56628540203047) (lf 112162668904506) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306960662733) (lf 1022435872735952918) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584211023) (lf 118756785979406) (lf 7584211023) (lf 7584211023)) (node (lf 3375473) (lf 8560145025396877279270) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1384601) (lf 16912523388) (lf 127557845188696) (lf 1384601)) (node (lf 11216124826914795094032) (lf 1135020364117164086) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 102762974726248130400518164) (lf 6124958620587021942796) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114800375) (lf 8117261029244364079126) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161207443) (lf 138547391594580) (lf 14161207443) (lf 14161207443)) (node (lf 69823216705583) (lf 1135019264605585484) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114603735) (lf 7231952416195958210572) (lf 17114603735) (lf 17114603735)) (node (lf 3326217) (lf 7305703371390492999706) (lf 3326217) (lf 3326217))) (node (node (lf 6241394701) (lf 7527109347266800336942) (lf 6241394701) (lf 6241394701)) (node (lf 5436416071) (lf 9298194964217533874272) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915977) (lf 7969687072256372719630) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408207) (lf 8560145022098342395936) (lf 3408207) (lf 3408207))) (node (node (lf 3288670245) (lf 126457528238156) (lf 3288670245) (lf 3288670245)) (node (lf 44535523106831) (lf 1022413883174158368) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718383) (lf 7674539170375017906196) (lf 17114718383) (lf 17114718383)) (node (lf 3449251) (lf 7674728336952530599984) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335435) (lf 11678031918) (lf 104466221613116) (lf 1335435)) (node (lf 3959808043) (lf 123159664394326) (lf 3959808043) (lf 3959808043)) (node (lf 62127843434573) (lf 1022438072832983078) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367919390896) (lf 6494001592850987663380) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 112159649513604) (lf 136348502523958) (lf 112159649513604) (lf 112159649513604)) (node (lf 93696104730989123407855654) (lf 1135043453861691446) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769431) (lf 81373255860236) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521933528) (lf 8560036930209727168534) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 963853893275631750) (lf 1135030260460388448) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416589985) (lf 1080977167783460942) (lf 12416589985) (lf 12416589985)) (node (lf 15101272273) (lf 107761535320076) (lf 15101272273) (lf 15101272273)) (node (lf 3162407) (lf 104463939911706) (lf 3162407) (lf 3162407))) (node (node (lf 1288063580436119566) (lf 1080959575597416494) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 5302231115) (lf 1022435872064864268) (lf 5302231115) (lf 5302231115)) (node (lf 1941731) (lf 7674593210272011567118) (lf 1941731) (lf 1941731)) (node (lf 3211609) (lf 91270471270436) (lf 3211609) (lf 3211609)))) (node (node (node (lf 188423) (lf 1105974) (lf 107764890763326) (lf 188423)) (node (lf 26941189349391) (lf 131956831289446) (lf 26941189349391) (lf 26941189349391)) (node (lf 123709085556937) (lf 1022421581634715708) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007219) (lf 8117414150532183326740) (lf 2007219) (lf 2007219))) (node (node (lf 2214731791) (lf 1008918475777507404) (lf 2214731791) (lf 2214731791)) (node (lf 94905178115550791936065562) (lf 1008908577555513402) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117015867454455960) (lf 8559982881516640485388) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 139104127525053) (lf 104463671476246) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12416393367) (lf 1135039056553410672) (lf 12416393367) (lf 12416393367)) (node (lf 55531042054213) (lf 1035951066443415636) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598382910851810972958756) (lf 6493920524759159963662) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3424567) (lf 7010501426313609642016) (lf 3424567) (lf 3424567))) (node (node (lf 12013854883) (lf 12482723894) (lf 12013854883) (lf 12013854883)) (node (lf 51132458639373) (lf 1022420479438716948) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693645) (lf 7969849201842958352398) (lf 7315693645) (lf 7315693645)) (node (lf 3408231) (lf 96768163708966) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1106053) (lf 1089636) (lf 127556503011396) (lf 1106053)) (node (lf 105015105904807) (lf 112155823800374) (lf 105015105904807) (lf 105015105904807)) (node (lf 1728707) (lf 13959454800) (lf 1728707) (lf 1728707)) (node (lf 16913465589) (lf 118757188632596) (lf 16913465589) (lf 16913465589))) (node (node (lf 11879587985) (lf 1144027564110495822) (lf 11879587985) (lf 11879587985)) (node (lf 1548349) (lf 9298276008120105762874) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 90169349013516) (lf 6241820749) (lf 6241820749)) (node (lf 3293443) (lf 7305631313796454940698) (lf 3293443) (lf 3293443))) (node (node (lf 4093911067) (lf 136351119769646) (lf 4093911067) (lf 4093911067)) (node (lf 127008023060679) (lf 8486511197877514797142) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 7969669057857863204878) (lf 1908841) (lf 1908841)) (node (lf 3260741) (lf 96767761055776) (lf 3260741) (lf 3260741))) (node (node (lf 127005338443943) (lf 123157785346106) (lf 127005338443943) (lf 127005338443943)) (node (lf 121509793800333) (lf 1022405086678351898) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927727) (lf 5903633724897170210836) (lf 7449927727) (lf 7449927727)) (node (lf 3482023) (lf 108862791794726) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006739467) (lf 17046757502) (lf 1006739467) (lf 1006739467)) (node (lf 16174686377) (lf 138546787287094) (lf 16174686377) (lf 16174686377)) (node (lf 12618104419557713788998) (lf 7674485122781442850828) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17114783959) (lf 6493974572352735019030) (lf 17114783959) (lf 17114783959))) (node (node (lf 1220629) (lf 139647037456468) (lf 1220629) (lf 1220629)) (node (lf 8523341879) (lf 9150548943038434689100) (lf 8523341879) (lf 8523341879)) (node (lf 2089167) (lf 7010609501709550452748) (lf 2089167) (lf 2089167)) (node (lf 3293461) (lf 6936804518712649908250) (lf 3293461) (lf 3293461))) (node (node (lf 6241624085) (lf 8264979110216524578862) (lf 6241624085) (lf 6241624085)) (node (lf 5973286981) (lf 9372081019704308629600) (lf 5973286981) (lf 5973286981)) (node (lf 1117024664621465800) (lf 6493974567954688507918) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3539279) (lf 107762877497376) (lf 3539279) (lf 3539279))) (node (node (lf 7046832169) (lf 139651667968076) (lf 7046832169) (lf 7046832169)) (node (lf 12322920481182758518798) (lf 1022425977802244128) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129722499121) (lf 84672327663636) (lf 62129722499121) (lf 62129722499121)) (node (lf 3391869) (lf 8117504237917893689392) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 548883) (lf 3539325) (lf 103366441533496) (lf 548883)) (node (lf 15637749927) (lf 126457662455886) (lf 15637749927) (lf 15637749927)) (node (lf 114912858267791) (lf 15235022880) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510795824) (lf 6936696429023057936404) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403045515) (lf 113258757996598) (lf 10403045515) (lf 10403045515)) (node (lf 12550824099) (lf 1135024762163740726) (lf 12550824099) (lf 12550824099)) (node (lf 14564384967) (lf 5903624713299868942348) (lf 14564384967) (lf 14564384967)) (node (lf 66527500640313) (lf 7305631311597431685142) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83572884127876) (lf 1135024762163740677) (lf 83572884127876) (lf 83572884127876)) (node (lf 140200551866543) (lf 1035940071327170636) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332555800609) (lf 103363488743436) (lf 53332555800609) (lf 53332555800609)) (node (lf 3375389) (lf 7010609509406131847194) (lf 3375389) (lf 3375389))) (node (node (lf 2214813711) (lf 9371783754641110941742) (lf 2214813711) (lf 2214813711)) (node (lf 13490512069) (lf 1022398488668962828) (lf 13490512069) (lf 13490512069)) (node (lf 1117024664621220008) (lf 7674566188674247294990) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3375445) (lf 8117504229121800667168) (lf 3375445) (lf 3375445)))) (node (node (node (lf 7158066364012550996100) (lf 95663149137925) (lf 8117459208518689669180) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 15033204832) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192721) (lf 1022421580829409328) (lf 62128917192721) (lf 62128917192721)) (node (lf 958547) (lf 8117360107336654782484) (lf 958547) (lf 958547))) (node (node (lf 5301985295) (lf 927843786745823290) (lf 5301985295) (lf 5301985295)) (node (lf 11511308765289750265880) (lf 8855355991966666555450) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103972048137830297449857048) (lf 7969669056758351577100) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1121530463204868280) (lf 6936804516513626652694) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 2214797335) (lf 131948912345095) (lf 2214797335) (lf 2214797335)) (node (lf 104465954111648) (lf 1008919572940324942) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709890896033) (lf 7969930265536739541004) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506477) (lf 108861986488346) (lf 3506477) (lf 3506477))) (node (node (lf 270353) (lf 8855401021365870575662) (lf 270353) (lf 270353)) (node (lf 13893214411) (lf 1022399588314824718) (lf 13893214411) (lf 13893214411)) (node (lf 1958059) (lf 7010555459613533536270) (lf 1958059) (lf 1958059)) (node (lf 3375457) (lf 103365099356196) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1368199) (lf 13691297868) (lf 8117540274411494113342) (lf 1368199)) (node (lf 91277957943850287122169894) (lf 138554572243056) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132506252353737) (lf 15235268670) (lf 132506252353737) (lf 132506252353737)) (node (lf 1859763) (lf 7969849205141493235732) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 1117004866834595916) (lf 5435957261) (lf 5435957261)) (node (lf 103916399648939) (lf 9150548933142830039098) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728667) (lf 6936696424625011425292) (lf 1728667) (lf 1728667)) (node (lf 1139544861982818492) (lf 114359276273686) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 12416458905) (lf 1144052852877934716) (lf 12416458905) (lf 12416458905)) (node (lf 109964384813188) (lf 131948912345172) (lf 109964384813188) (lf 109964384813188)) (node (lf 108203214782563847118798886) (lf 8117234003248553295886) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309881) (lf 7010510433512864399392) (lf 3309881) (lf 3309881))) (node (node (lf 92370051022980) (lf 15033172022) (lf 92370051022980) (lf 92370051022980)) (node (lf 100344827939107644646129676) (lf 1044959918052671508) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980517101) (lf 107761669537806) (lf 16980517101) (lf 16980517101)) (node (lf 3309929) (lf 101166210285606) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1187973) (lf 15436144742) (lf 120959567364166) (lf 1187973)) (node (lf 8781442908838841073806) (lf 1135019264605519926) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51133264076821) (lf 15235481688) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147447) (lf 6493947550754970746902) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 123154362794068) (lf 1543675923) (lf 1543675923)) (node (lf 16980091067) (lf 9298086866831360507980) (lf 16980091067) (lf 16980091067)) (node (lf 16980353229) (lf 7010555458514021908492) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 7010501423015074758682) (lf 3547567) (lf 3547567))) (node (node (lf 4093861901) (lf 95663149203502) (lf 4093861901) (lf 4093861901)) (node (lf 7896134315035445444742) (lf 8855473100950141190230) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500754985) (lf 6125012664882062114830) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342663) (lf 7674692299359418548256) (lf 3342663) (lf 3342663))) (node (node (lf 1035923583082487942) (lf 138550948364346) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8707800064226900869260) (lf 1022431474957811738) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114734831) (lf 82473304375316) (lf 17114734831) (lf 17114734831)) (node (lf 3424627) (lf 127554489745446) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 118759604551736) (lf 1335429)) (node (lf 12416589993) (lf 14362001492) (lf 12416589993) (lf 12416589993)) (node (lf 13893197967) (lf 1044959919126413348) (lf 13893197967) (lf 13893197967)) (node (lf 132507057856721) (lf 7674566191972782178324) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13624369291) (lf 117656670355510) (lf 13624369291) (lf 13624369291)) (node (lf 31339772796967) (lf 1135030259721961526) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430036119) (lf 6789068428839538032652) (lf 14430036119) (lf 14430036119)) (node (lf 136905775456473) (lf 8560009908611962896406) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5838675991) (lf 123154228609120) (lf 5838675991) (lf 5838675991)) (node (lf 12819341473) (lf 8855473095452583051340) (lf 12819341473) (lf 12819341473)) (node (lf 1585320401323098144) (lf 8117423153333391573004) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3359007) (lf 103364428267546) (lf 3359007) (lf 3359007))) (node (node (lf 4228128783) (lf 9298077843139431333934) (lf 4228128783) (lf 4228128783)) (node (lf 14027399365) (lf 1022407284762116108) (lf 14027399365) (lf 14027399365)) (node (lf 892971) (lf 87970459942926) (lf 892971) (lf 892971)) (node (lf 3359063) (lf 118757993938976) (lf 3359063) (lf 3359063)))) (node (node (node (lf 565253) (lf 1008901983103090734) (lf 8117540273311982485564) (lf 565253)) (node (lf 4094042149) (lf 138553498501216) (lf 4094042149) (lf 4094042149)) (node (lf 101553901350691461164236816) (lf 1022435874480783408) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974899) (lf 7674674278363839266836) (lf 974899) (lf 974899))) (node (node (lf 783705509597364358) (lf 1035930177802911802) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16711622809) (lf 927843783457488954) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930377) (lf 6493947545257412608012) (lf 136904298930377) (lf 136904298930377)) (node (lf 2072701) (lf 7305757412386998288406) (lf 2072701) (lf 2072701))) (node (node (lf 3825410069) (lf 1080990363466727526) (lf 3825410069) (lf 3825410069)) (node (lf 13356277955) (lf 1117005965339426894) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 118756651761676) (lf 843875) (lf 843875)) (node (lf 3457327) (lf 8117540254620284813338) (lf 3457327) (lf 3457327))) (node (node (lf 15100813465) (lf 8486511175887282241582) (lf 15100813465) (lf 15100813465)) (node (lf 1695947) (lf 1022431474152505358) (lf 1695947) (lf 1695947)) (node (lf 1071986468854513834) (lf 96766553096206) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3514795) (lf 104464611000356) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335877) (lf 1089620) (lf 127556100358206) (lf 335877)) (node (lf 91277957943849737030778894) (lf 139654889193596) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8855378520966094717072) (lf 1022435875957178438) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8389599349) (lf 8117450179329202356244) (lf 8389599349) (lf 8389599349))) (node (node (lf 9731956877) (lf 963883579015348302) (lf 9731956877) (lf 9731956877)) (node (lf 105015911276699) (lf 8855446063959214129210) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555767885) (lf 7674566187574735667212) (lf 53332555767885) (lf 53332555767885)) (node (lf 1720444884832141374) (lf 127553416003606) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1269787) (lf 113261375242286) (lf 1269787) (lf 1269787)) (node (lf 56630687899719) (lf 1135033558256894036) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777063) (lf 6493929531958414721038) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473723) (lf 8117315077937450762272) (lf 3473723) (lf 3473723))) (node (node (lf 56628003282983) (lf 16643981366) (lf 56628003282983) (lf 56628003282983)) (node (lf 121509793849485) (lf 1022413882503069718) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 8117504219226196017166) (lf 1957999) (lf 1957999)) (node (lf 3506539) (lf 7231979452087373643814) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1253521) (lf 16644087928) (lf 120960238452816) (lf 1253521)) (node (lf 1450033) (lf 113256409186358) (lf 1450033) (lf 1450033)) (node (lf 102762089264516544363790356) (lf 15571116136) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986798679) (lf 7231817313704694988822) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 136348368306260) (lf 14161191059) (lf 14161191059)) (node (lf 4228341815) (lf 1035940071327039564) (lf 4228341815) (lf 4228341815)) (node (lf 1843407) (lf 96766418878476) (lf 1843407) (lf 1843407)) (node (lf 3227913) (lf 91269800181786) (lf 3227913) (lf 3227913))) (node (node (lf 4093911061) (lf 1035923578652377134) (lf 4093911061) (lf 4093911061)) (node (lf 8486466157489704943750) (lf 1135030259721994336) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803303) (lf 7231817309306648477710) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457357) (lf 7674701306558673305632) (lf 3457357) (lf 3457357))) (node (node (lf 3288670247) (lf 117661435084876) (lf 3288670247) (lf 3288670247)) (node (lf 1695823) (lf 15234973722) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 6789095454835348815892) (lf 16040911055) (lf 16040911055)) (node (lf 3375481) (lf 103365904662576) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335431) (lf 9060139013) (lf 7969849227131725791292) (lf 1335431)) (node (lf 1400875) (lf 16107044948) (lf 1400875) (lf 1400875)) (node (lf 8781587041621250719886) (lf 1022424878693253158) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1085498367919587536) (lf 87970862596116) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 630797) (lf 126452897726518) (lf 630797) (lf 630797)) (node (lf 34638307680295) (lf 1117019159478976566) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287348821) (lf 7969660049559096819724) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641238713) (lf 6936723451720333836310) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 118207768879251) (lf 1135030259721961477) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685090993) (lf 9372062994310682837068) (lf 12685090993) (lf 12685090993)) (node (lf 15101305049) (lf 7969876222341210996748) (lf 15101305049) (lf 15101305049)) (node (lf 3178789) (lf 7969849208440028119066) (lf 3178789) (lf 3178789))) (node (node (lf 4228046863) (lf 1008901980485746734) (lf 4228046863) (lf 4228046863)) (node (lf 15638077641) (lf 1022421578413490188) (lf 15638077641) (lf 15638077641)) (node (lf 614443) (lf 6936723447322287325198) (lf 614443) (lf 614443)) (node (lf 3490135) (lf 6789149506826970382372) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1613957) (lf 1135002772669693998) (lf 7674728344649111994430) (lf 1613957)) (node (lf 11068532865974057385996) (lf 16643981412) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 132506252353743) (lf 1022421581366280248) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023669) (lf 7010609506107596963860) (lf 2023669) (lf 2023669))) (node (node (lf 927837190347636870) (lf 927853682484691020) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 94905178124558541550665770) (lf 9150512904345811009594) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117015867454570648) (lf 7674539165976971395084) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 14020088513050138345532) (lf 7969849206241004863510) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5973155865) (lf 1144040758250029158) (lf 5973155865) (lf 5973155865)) (node (lf 14161600707) (lf 1080981565829988436) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 5682263785514463297550) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260721) (lf 6125057710773940551712) (lf 3260721) (lf 3260721))) (node (node (lf 11208532131) (lf 8855473078959908634670) (lf 11208532131) (lf 11208532131)) (node (lf 51132727140421) (lf 1022405086275698708) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194637) (lf 103363622961166) (lf 7584194637) (lf 7584194637)) (node (lf 3457381) (lf 127554355527716) (lf 3457381) (lf 3457381)))) (node (node (node (lf 598041) (lf 15033475168) (lf 114362363281476) (lf 598041)) (node (lf 97318524477583) (lf 1135009369000722486) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 1022435876628267088) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 8117504222524730900500) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805715085) (lf 1117005966212005966) (lf 10805715085) (lf 10805715085)) (node (lf 855787295844155546) (lf 1135009369001066554) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510321741) (lf 6125057699778824273932) (lf 6510321741) (lf 6510321741)) (node (lf 17114718399) (lf 6936696432321592819738) (lf 17114718399) (lf 17114718399))) (node (node (lf 102264984453258) (lf 11677761582) (lf 102264984453258) (lf 102264984453258)) (node (lf 98531217785703672605851654) (lf 1135043453861691476) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394310) (lf 7231799294908138962958) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3547567) (lf 7674638256163890004000) (lf 3547567) (lf 3547567))) (node (node (lf 88859811084653856798556166) (lf 113262180548666) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301325) (lf 1022438071759241238) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584210991) (lf 120955809267726) (lf 7584210991) (lf 7584210991)) (node (lf 3408241) (lf 104464745218086) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1646745) (lf 16912539772) (lf 127558113624156) (lf 1646745)) (node (lf 11879702697) (lf 123151745450038) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 6493893502061884063756) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 8559982887014198624278) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 138547525812308) (lf 12013756563) (lf 12013756563)) (node (lf 8523341883) (lf 1144026463994544204) (lf 8523341883) (lf 8523341883)) (node (lf 17114603727) (lf 7674674273965792755724) (lf 17114603727) (lf 17114603727)) (node (lf 3162383) (lf 7674638252865355120666) (lf 3162383) (lf 3162383))) (node (node (lf 6241624097) (lf 7600896323561772761134) (lf 6241624097) (lf 6241624097)) (node (lf 5973286983) (lf 9371981940512506298464) (lf 5973286983) (lf 5973286983)) (node (lf 136904835915945) (lf 8117261024846317568014) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440975) (lf 104464342564896) (lf 3440975) (lf 3440975))) (node (node (lf 3825541157) (lf 131955086458956) (lf 3825541157) (lf 3825541157)) (node (lf 43435743043599) (lf 1022418281220735008) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040714415) (lf 7969687075554907602964) (lf 16040714415) (lf 16040714415)) (node (lf 3187075) (lf 8117450194722365145136) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597579) (lf 95661135872005) (lf 7969876248729490063420) (lf 1597579)) (node (lf 11745452195) (lf 131955757547606) (lf 11745452195) (lf 11745452195)) (node (lf 62128917192783) (lf 1044959919260631078) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367650955440) (lf 6789149498030877360148) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 112159850864772) (lf 138546787041285) (lf 112159850864772) (lf 112159850864772)) (node (lf 93696104730989123407855638) (lf 7600977394952135344186) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769429) (lf 5903633720499123699724) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531563521933496) (lf 91269531746326) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 117657945956486) (lf 1144037459715145824) (lf 117657945956486) (lf 117657945956486)) (node (lf 855787295642878112) (lf 1135020364117213262) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 15101272225) (lf 7674737324360576057356) (lf 15101272225) (lf 15101272225)) (node (lf 3375405) (lf 8117450182627737239578) (lf 3375405) (lf 3375405))) (node (node (lf 1288063580436086798) (lf 1116988373153251374) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 5167996995) (lf 1022438071088152588) (lf 5167996995) (lf 5167996995)) (node (lf 1941707) (lf 7969741115451901263886) (lf 1941707) (lf 1941707)) (node (lf 3227993) (lf 7010555471708161441828) (lf 3227993) (lf 3227993)))) (node (node (node (lf 319495) (lf 12482723845) (lf 7969885257028256448574) (lf 319495)) (node (lf 34637904994343) (lf 136354877866086) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178579145) (lf 1022438074309378108) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023651) (lf 8560136008302017871892) (lf 2023651) (lf 2023651))) (node (node (lf 3288473615) (lf 112159112331340) (lf 3288473615) (lf 3288473615)) (node (lf 94905178124557991190806554) (lf 1080966172667183162) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810643) (lf 84671790792716) (lf 1810643) (lf 1810643)) (node (lf 139104597410012) (lf 7969885235038023893014) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 14563877015) (lf 1144046255808168048) (lf 14563877015) (lf 14563877015)) (node (lf 55531042086981) (lf 1080987063388209236) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 6789068429939049660430) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473719) (lf 7231862355198526914592) (lf 3473719) (lf 3473719))) (node (node (lf 12013887651) (lf 13690830902) (lf 12013887651) (lf 12013887651)) (node (lf 100344827939109294114947140) (lf 1022425976996937748) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 893029) (lf 8117423154432903200782) (lf 893029) (lf 893029)) (node (lf 3424615) (lf 6936804525309719674918) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1187975) (lf 819207) (lf 8117504250012521594950) (lf 1187975)) (node (lf 105015105904783) (lf 1008918473160097846) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728659) (lf 15235416144) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 120956211920916) (lf 2023543) (lf 2023543))) (node (node (lf 14027071633) (lf 117653516222469) (lf 14027071633) (lf 14027071633)) (node (lf 499771) (lf 9372080998813587701818) (lf 499771) (lf 499771)) (node (lf 8389369941) (lf 6936723446222775697420) (lf 8389369941) (lf 8389369941)) (node (lf 3416479) (lf 7674566195271317061658) (lf 3416479) (lf 3416479))) (node (node (lf 6241394715) (lf 138550143057966) (lf 6241394715) (lf 6241394715)) (node (lf 118211393151171) (lf 8855446079352376918102) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454243941) (lf 8117243010447808053262) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342661) (lf 7010591498306157215776) (lf 3342661) (lf 3342661))) (node (node (lf 127005338427555) (lf 12483067962) (lf 127005338427555) (lf 127005338427555)) (node (lf 130305886822541) (lf 1022413882771505178) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735119) (lf 6124994653782087483412) (lf 8523735119) (lf 8523735119)) (node (lf 3506545) (lf 8117504232420335550502) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9597722763) (lf 102263507337270) (lf 9597722763) (lf 9597722763)) (node (lf 16174686353) (lf 1008923970718318646) (lf 16174686353) (lf 16174686353)) (node (lf 12618104419557713788950) (lf 7969633027961332547596) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577781975) (lf 6789122477532624715798) (lf 16577781975) (lf 16577781975))) (node (node (lf 5704425491) (lf 117656804687958) (lf 5704425491) (lf 5704425491)) (node (lf 8523341871) (lf 9298122895628379537484) (lf 8523341871) (lf 8523341871)) (node (lf 17114521807) (lf 7674692288364302270476) (lf 17114521807) (lf 17114521807)) (node (lf 3326229) (lf 7010591495007622332442) (lf 3326229) (lf 3326229))) (node (node (lf 6241624077) (lf 837765194913890350) (lf 6241624077) (lf 6241624077)) (node (lf 7047028805) (lf 1135033558256894052) (lf 7047028805) (lf 7047028805)) (node (lf 1117024664621465768) (lf 6789122473134578204686) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3178833) (lf 7674737335355692335136) (lf 3178833) (lf 3178833))) (node (node (lf 7046897705) (lf 13825114190) (lf 7046897705) (lf 7046897705)) (node (lf 12322920480632667160590) (lf 1022431475360464928) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129454063665) (lf 6051252713483388846100) (lf 62129454063665) (lf 62129454063665)) (node (lf 3416479) (lf 114361021104176) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 104465953177656) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 131955220676686) (lf 11879653541) (lf 11879653541)) (node (lf 16040730831) (lf 1022408385884373028) (lf 16040730831) (lf 16040730831)) (node (lf 132507192074449) (lf 7010483405318030360596) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11476787339) (lf 5637586949) (lf 11476787339) (lf 11476787339)) (node (lf 12550824083) (lf 123152013983798) (lf 12550824083) (lf 12550824083)) (node (lf 16577667287) (lf 6051198665889813790732) (lf 16577667287) (lf 16577667287)) (node (lf 13872496543863466164312) (lf 7674566193072293806102) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10000416900) (lf 1135024762902249558) (lf 10000416900) (lf 10000416900)) (node (lf 139650796044462) (lf 1080976068271964236) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332555735073) (lf 7231979437793722482700) (lf 53332555735073) (lf 53332555735073)) (node (lf 3473693) (lf 7969840201240773361690) (lf 3473693) (lf 3473693))) (node (node (lf 4228128795) (lf 7600977388355065577518) (lf 4228128795) (lf 4228128795)) (node (lf 14027399367) (lf 1022399588180606988) (lf 14027399367) (lf 14027399367)) (node (lf 909421) (lf 7969714093854136991758) (lf 909421) (lf 909421)) (node (lf 3424597) (lf 114359947362336) (lf 3424597) (lf 3424597)))) (node (node (node (lf 106501) (lf 95666572001326) (lf 108864268189756) (lf 106501)) (node (lf 837765199679471754) (lf 126458870415456) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 101553310987325458780586000) (lf 1022424879364341808) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958515) (lf 96766955749396) (lf 958515) (lf 958515))) (node (node (lf 81605370723237347941498886) (lf 102263507550266) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11511308765289750265880) (lf 9150503897146556252218) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136904298930391) (lf 82472767504396) (lf 136904298930391) (lf 136904298930391)) (node (lf 1024123) (lf 7969822184643240591382) (lf 1024123) (lf 1024123))) (node (node (lf 3825410071) (lf 131950455947364) (lf 3825410071) (lf 3825410071)) (node (lf 103366442483872) (lf 8486511193479468286030) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709622460577) (lf 8117504218126684389388) (lf 123709622460577) (lf 123709622460577)) (node (lf 3359023) (lf 7969930273233320935450) (lf 3359023) (lf 3359023))) (node (node (lf 794657) (lf 9150548926545760272430) (lf 794657) (lf 794657)) (node (lf 13758980291) (lf 1022401787338113038) (lf 13758980291) (lf 13758980291)) (node (lf 1859787) (lf 7305703364793423233038) (lf 1859787) (lf 1859787)) (node (lf 3408225) (lf 7231979450987862016036) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1630343) (lf 13691314252) (lf 8560262132181328658494) (lf 1630343)) (node (lf 91277957880799342247591950) (lf 139654083887216) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 132506252353681) (lf 1022425980218163268) (lf 132506252353681) (lf 132506252353681)) (node (lf 1728691) (lf 8117423157731438084116) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 1135019264605519877) (lf 3288604689) (lf 3288604689)) (node (lf 103916399648923) (lf 9298122885732774887482) (lf 103916399648923) (lf 103916399648923)) (node (lf 1663131) (lf 7010483400919983849484) (lf 1663131) (lf 1663131)) (node (lf 2089087) (lf 8117540252421261557782) (lf 2089087) (lf 2089087))) (node (node (lf 14563942553) (lf 11677384750) (lf 14563942553) (lf 14563942553)) (node (lf 112163408068740) (lf 136347495727188) (lf 112163408068740) (lf 112163408068740)) (node (lf 108202919607636519910162470) (lf 81373390077966) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3359035) (lf 7305658338692754096160) (lf 3359035) (lf 3359035))) (node (node (lf 11074289796) (lf 819254) (lf 11074289796) (lf 11074289796)) (node (lf 100344827939109294114897932) (lf 15234924564) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175177933) (lf 7674737325460087685134) (lf 16175177933) (lf 16175177933)) (node (lf 3359083) (lf 7010609516003201613862) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1253509) (lf 16107044869) (lf 127556637229126) (lf 1253509)) (node (lf 8781505959783715651726) (lf 1144026463994478646) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972254741) (lf 1044959922884509788) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800679) (lf 6789095455934860443670) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 9060515924) (lf 10134659219) (lf 10134659219)) (node (lf 16912982202) (lf 963882476215369804) (lf 16912982202) (lf 16912982202)) (node (lf 139103322218701) (lf 7231916387398939181068) (lf 139103322218701) (lf 139103322218701)) (node (lf 3383707) (lf 90170288537626) (lf 3383707) (lf 3383707))) (node (node (lf 6241345549) (lf 963865983540707374) (lf 6241345549) (lf 6241345549)) (node (lf 8486430125394151096454) (lf 9150666042126304673878) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 6493947546356924235790) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375437) (lf 8117414157129253093408) (lf 3375437) (lf 3375437))) (node (node (lf 1035923583015338118) (lf 139650460008506) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132620) (lf 1022435873004388378) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194319) (lf 5903651739295679725588) (lf 16175194319) (lf 16175194319)) (node (lf 3473779) (lf 6936804530807277813808) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 120958627840056) (lf 1597573)) (node (lf 15637815465) (lf 15033172052) (lf 15637815465) (lf 15637815465)) (node (lf 16040714439) (lf 15235055652) (lf 16040714439) (lf 16040714439)) (node (lf 132507057856689) (lf 7969714097152671875092) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7453250302387237781643) (lf 123154362794038) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34638441930791) (lf 1144037459110920246) (lf 34638441930791) (lf 34638441930791)) (node (lf 16577650839) (lf 6936642381429482881036) (lf 16577650839) (lf 16577650839)) (node (lf 136905775456441) (lf 87970996813846) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838659603) (lf 123154362826848) (lf 5838659603) (lf 5838659603)) (node (lf 12819308721) (lf 9150621000632472748108) (lf 12819308721) (lf 12819308721)) (node (lf 1585320401323032608) (lf 8560145011103226118156) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3408159) (lf 7231979445490303877146) (lf 3408159) (lf 3408159))) (node (node (lf 1812127759) (lf 8265069182209072152622) (lf 1812127759) (lf 1812127759)) (node (lf 14564270277) (lf 1022408384273760268) (lf 14564270277) (lf 14564270277)) (node (lf 909411) (lf 6125057700878335901710) (lf 909411) (lf 909411)) (node (lf 3408215) (lf 8560280130087163756576) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1155205) (lf 1080959577141149742) (lf 118759872987196) (lf 1155205)) (node (lf 3288637453) (lf 139653010145376) (lf 3288637453) (lf 3288637453)) (node (lf 132505178595533) (lf 1044959919931719728) (lf 132505178595533) (lf 132505178595533)) (node (lf 811059) (lf 7969822183543728963604) (lf 811059) (lf 811059))) (node (node (lf 927820697673220230) (lf 1080966174210916410) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 136351858360472) (lf 8265069188806141919290) (lf 136351858360472) (lf 136351858360472)) (node (lf 136904298930329) (lf 6789095450437302304780) (lf 136904298930329) (lf 136904298930329)) (node (lf 14020088513050675347548) (lf 8117414151631694954518) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5972893717) (lf 1117019160351539302) (lf 5972893717) (lf 5972893717)) (node (lf 13624713411) (lf 9150621001731984375886) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 120955675049996) (lf 1892579) (lf 1892579)) (node (lf 3506479) (lf 118757591285786) (lf 3506479) (lf 3506479))) (node (node (lf 15100813457) (lf 9298167915131978907694) (lf 15100813457) (lf 15100813457)) (node (lf 1663171) (lf 1044959917650018318) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 101164599672846) (lf 1941613) (lf 1941613)) (node (lf 3375461) (lf 108862657576996) (lf 3375461) (lf 3375461)))) (node (node (node (lf 598021) (lf 14362386518) (lf 8117459212916736180292) (lf 598021)) (node (lf 97318524510375) (lf 918836583665713206) (lf 97318524510375) (lf 97318524510375)) (node (lf 8855446076609906966672) (lf 1022438074980466758) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8121131109) (lf 107762072190996) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805715087) (lf 1008919575289135182) (lf 10805715087) (lf 10805715087)) (node (lf 105015911211163) (lf 9298167921729048674362) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725987057749) (lf 7969714092754625363980) (lf 68725987057749) (lf 68725987057749)) (node (lf 1720444884832075838) (lf 6125039693076896153626) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 483355) (lf 11677630510) (lf 483355) (lf 483355)) (node (lf 56630687883331) (lf 1117024657037197396) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805324288199) (lf 6789077437138304417806) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506491) (lf 91270202834976) (lf 3506491) (lf 3506491))) (node (node (lf 30239724199971) (lf 16912449590) (lf 30239724199971) (lf 30239724199971)) (node (lf 121510062301381) (lf 1022418280549646358) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211047) (lf 114358739402766) (lf 7584211047) (lf 7584211047)) (node (lf 3539307) (lf 7969849215037097885734) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1384593) (lf 16644104312) (lf 8560280160873489334360) (lf 1384593)) (node (lf 3288719377) (lf 1080977167783411766) (lf 3288719377) (lf 3288719377)) (node (lf 102762974726248130400632852) (lf 5460875833932270125068) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986798647) (lf 7674539171474529533974) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 136348502523988) (lf 10403111059) (lf 10403111059)) (node (lf 69823216705591) (lf 1080976068271833164) (lf 69823216705591) (lf 69823216705591)) (node (lf 2089185) (lf 6936804511016068513804) (lf 2089185) (lf 2089185)) (node (lf 3260681) (lf 6936768489915630878746) (lf 3260681) (lf 3260681))) (node (node (lf 6241394709) (lf 1116988373153005614) (lf 6241394709) (lf 6241394709)) (node (lf 1646665) (lf 1144037459110953056) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 7305604285601620901902) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490125) (lf 7969849211738563002400) (lf 3490125) (lf 3490125))) (node (node (lf 3825541159) (lf 123158993305676) (lf 3825541159) (lf 3825541159)) (node (lf 44535523139655) (lf 1022407286104293408) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 6936669407425293664276) (lf 16040911023) (lf 16040911023)) (node (lf 3408249) (lf 8117423173124600873008) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597575) (lf 113258757996549) (lf 8117423179721670639676) (lf 1597575)) (node (lf 385067) (lf 16643981396) (lf 385067) (lf 385067)) (node (lf 1712209) (lf 1022425978204897318) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587504) (lf 7010501419716539875348) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 79174300680324) (lf 131950455947318) (lf 79174300680324) (lf 79174300680324)) (node (lf 34638307680279) (lf 1135033558256894006) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426882133) (lf 8117234002149041668108) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905641107641) (lf 7010510428015306260502) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 83573018345606) (lf 1135030260326170720) (lf 83573018345606) (lf 83573018345606)) (node (lf 12685090977) (lf 9372081008709192351820) (lf 12685090977) (lf 12685090977)) (node (lf 15101305041) (lf 8117450174931155845132) (lf 15101305041) (lf 15101305041)) (node (lf 3195173) (lf 8117423161029972967450) (lf 3195173) (lf 3195173))) (node (node (lf 1288047087359016974) (lf 95664223191086) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 15638143177) (lf 1022425976460066828) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133264657432618) (lf 7010510423617259749390) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3539287) (lf 6936723459416915230756) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1105927) (lf 1144009971924451374) (lf 7969876249829001691198) (lf 1105927)) (node (lf 11068532865973654683660) (lf 16912449636) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 123709085573265) (lf 1022435875017654328) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007267) (lf 7231970434992514236436) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 112159246417996) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550665754) (lf 9298086856935755857978) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117012018962432152) (lf 7969687071156861091852) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 114852565098911132447113276) (lf 8117423158830949711894) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10268893333) (lf 1117024658043895920) (lf 10268893333) (lf 10268893333)) (node (lf 8338874188302428700867) (lf 1135024762163740756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 5903624714399380570126) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309873) (lf 6493992592248802672672) (lf 3309873) (lf 3309873))) (node (node (lf 12013838499) (lf 9298194936729743179822) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 1022413882368851988) (lf 44535388872717) (lf 44535388872717)) (node (lf 925805) (lf 7231979438893234110478) (lf 925805) (lf 925805)) (node (lf 3506533) (lf 6936768496512700645414) (lf 3506533) (lf 3506533)))) (node (node (node (lf 598057) (lf 15033491552) (lf 118760409858116) (lf 598057)) (node (lf 105015240155279) (lf 1144016568389681206) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761491) (lf 1022438075651555408) (lf 1761491) (lf 1761491)) (node (lf 7852564565) (lf 114359142055956) (lf 7852564565) (lf 7852564565))) (node (node (lf 11879456909) (lf 1135020364117164037) (lf 11879456909) (lf 11879456909)) (node (lf 846779546229620890) (lf 9298239979323086733370) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 8389402717) (lf 7010501415318493364236) (lf 8389402717) (lf 8389402717)) (node (lf 140204243271870) (lf 7010483408616565243930) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214813717) (lf 126455514972206) (lf 2214813717) (lf 2214813717)) (node (lf 98531217821732469624815622) (lf 1144052852273938516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394278) (lf 7305586271203111387150) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178821) (lf 7969786161343779700768) (lf 3178821) (lf 3178821))) (node (node (lf 96218610196643) (lf 12482936890) (lf 96218610196643) (lf 96218610196643)) (node (lf 130306155323533) (lf 1044959918186889238) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735143) (lf 127552879132686) (lf 8523735143) (lf 8523735143)) (node (lf 3441009) (lf 107763280150566) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1646761) (lf 17046683653) (lf 1646761) (lf 1646761)) (node (lf 11879702673) (lf 126450682986550) (lf 11879702673) (lf 11879702673)) (node (lf 48934106587207) (lf 6936615359831718608908) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130775) (lf 84672461881366) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 139646433132549) (lf 14161240211) (lf 14161240211)) (node (lf 4228309039) (lf 8265105227498765598796) (lf 4228309039) (lf 4228309039)) (node (lf 1761487) (lf 8117396131735627300876) (lf 1761487) (lf 1761487)) (node (lf 3244303) (lf 8117360110635189665818) (lf 3244303) (lf 3244303))) (node (node (lf 4093812749) (lf 837765193840148526) (lf 4093812749) (lf 4093812749)) (node (lf 7047028807) (lf 9298240000213807661152) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803273) (lf 84671925010446) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457359) (lf 7969876233336327274528) (lf 3457359) (lf 3457359))) (node (node (lf 7046766629) (lf 136353133035596) (lf 7046766629) (lf 7046766629)) (node (lf 12322920481182758551622) (lf 1022420480244023328) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1974385) (lf 8117261028144852451348) (lf 1974385) (lf 1974385)) (node (lf 3219847) (lf 107763951239216) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335443) (lf 95661135872007) (lf 8117450201319434911804) (lf 1335443)) (node (lf 12550791339) (lf 136353804124246) (lf 12550791339) (lf 12550791339)) (node (lf 53331750412305) (lf 15235072038) (lf 53331750412305) (lf 53331750412305)) (node (lf 1085497268139327664) (lf 7010510426915794632724) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1171471) (lf 138547525812278) (lf 1171471) (lf 1171471)) (node (lf 93696104730988573316399126) (lf 918836584202731578) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103971162662587912732344344) (lf 6124994649384040972300) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1121531563521802424) (lf 6936768487716607623190) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 117657878806662) (lf 126452763508836) (lf 117657878806662) (lf 117657878806662)) (node (lf 104466222612656) (lf 8265105228598277226574) (lf 104466222612656) (lf 104466222612656)) (node (lf 15101206689) (lf 7969885229540465754124) (lf 15101206689) (lf 15101206689)) (node (lf 3391789) (lf 107762474844186) (lf 3391789) (lf 3391789))) (node (node (lf 1288063580033433614) (lf 1135002771931168814) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 5167996939) (lf 1044959917515800588) (lf 5167996939) (lf 5167996939)) (node (lf 1941675) (lf 8117315068041846112270) (lf 1941675) (lf 1941675)) (node (lf 3277145) (lf 96768029491236) (lf 3277145) (lf 3277145)))) (node (node (node (lf 581639) (lf 12483338298) (lf 108864402407486) (lf 581639)) (node (lf 26941189316623) (lf 138553901154406) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353741) (lf 15235252284) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023635) (lf 103364025614356) (lf 2023635) (lf 2023635))) (node (node (lf 5435957263) (lf 112159246549068) (lf 5435957263) (lf 5435957263)) (node (lf 105016045559987) (lf 1135009369000935482) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810635) (lf 6125039685380314759180) (lf 1810635) (lf 1810635)) (node (lf 139104597409980) (lf 8117459187627968741398) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 10805780629) (lf 1144050653720461432) (lf 10805780629) (lf 10805780629)) (node (lf 97926090784102505085681668) (lf 1135030259721961556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 7010429358823966933006) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 90170691190816) (lf 3522871) (lf 3522871))) (node (node (lf 8338730055520019054755) (lf 13825065014) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100344237589254090412032012) (lf 1022431474555158548) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389501005) (lf 8560145012202737745934) (lf 8389501005) (lf 8389501005)) (node (lf 3457383) (lf 7010591501604692099110) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1253511) (lf 1106020) (lf 114362497499206) (lf 1253511)) (node (lf 131403384938639) (lf 112156897542198) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972369477) (lf 1022438076188426328) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523817079) (lf 127553281785876) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027202705) (lf 117656670355540) (lf 14027202705) (lf 14027202705)) (node (lf 8389107771) (lf 927853680135880780) (lf 8389107771) (lf 8389107771)) (node (lf 8389369933) (lf 7010510422517748121612) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 7969714100451206758426) (lf 3449251) (lf 3449251))) (node (node (lf 1812111373) (lf 139649654702126) (lf 1812111373) (lf 1812111373)) (node (lf 127007486173379) (lf 9298167937122211463254) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500755045) (lf 8559964868217642598414) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162439) (lf 7969822190140798730272) (lf 3162439) (lf 3162439))) (node (node (lf 783718705347707014) (lf 126456320278586) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 130306960629901) (lf 1022418280818081818) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735087) (lf 6789077440436839301140) (lf 8523735087) (lf 8523735087)) (node (lf 3539313) (lf 114360350015526) (lf 3539313) (lf 3539313)))) (node (node (node (lf 10403029131) (lf 102263641554998) (lf 10403029131) (lf 10403029131)) (node (lf 1080961229026295952) (lf 117654455762998) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12618104419557713690646) (lf 8117206980551277395980) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1144050661371723990) (lf 6936696430122569564182) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 5704458261) (lf 1035945571099918422) (lf 5704458261) (lf 5704458261)) (node (lf 12819325103) (lf 1008918473428697164) (lf 12819325103) (lf 12819325103)) (node (lf 139653010866382) (lf 7969840193544191967244) (lf 139653010866382) (lf 139653010866382)) (node (lf 3277079) (lf 7674674281662374150170) (lf 3277079) (lf 3277079))) (node (node (lf 10478164998020239933452) (lf 8855274920576303972398) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 5973352521) (lf 1135043453861691492) (lf 5973352521) (lf 5973352521)) (node (lf 1080992019110232232) (lf 6936696425724523053070) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3244369) (lf 7969885240535582031904) (lf 3244369) (lf 3244369))) (node (node (lf 11342766245) (lf 117661569302606) (lf 11342766245) (lf 11342766245)) (node (lf 14027448523) (lf 1022435873407041568) (lf 14027448523) (lf 14027448523)) (node (lf 13577312605488510992464) (lf 6125039689778361270292) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3441021) (lf 118759067680816) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p30695 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44ae2e891298d521b2a123d0830cce14b42e881cb0a920d2c1d685b705d2174435486cb100e203c37386e10fa61cb4123912185fe256a841c6670a7e174435481cb10de448414086410c8e420c143807300ee273408b82fb22521b7c40686caa25314b439d87bd053e1524088834b143e124427884baa243199c0e58c3105a20b6c33385d10d520b9452485b32236447e35a87f90dce201c364511b89ba285a882c5d10d520bf413882170a9930c62e886a9042a087c4ad827105fa15323a4cf750e63392c0b58d108dcb06ec0f34629843e099a123c1d70396085c1388605048e105c04f841484770be44e641d783ae08ec52583f585f627320ebc1d7149217041fa4547a206201a1fac1d714920fbc11d8a4b22021a9c2e686cb07e3201c37387f905c61ac21f7c653146908ee0eb8a49047608042e681cb0be217942f985eb1412290c4ad8a3d0b66273417b83ef13c60c042f28a430be6256c1388ff087df19bc353821b0506076c16f82b483b714b43a4874d0dba1b8439487bb0f9609342a483f50b2d0766372873083af075c0ec9101149507660eb8629146a16f429585cd039617c42f285f30bd62824521895b147a085c138911f03b21c9c394872b0dce1b7436f87d30f921ef4301859707de151a0ecc5f312b617c450485cd0396029412341d78476081451a85bd0a5608042e681cb03ae292c2f885e50be617ac5048a4312b628f410b8271223e30c42a287b90f761ef437386dd0dbe1f4c3e4872b0c06165c1f8824683af273417d86a9047628d429585cd03961b44406880f0dbe1b843de872d03ae256c0ed85e9147a290c88f854483af075c43782392242079c2f18a4283af08ec1028a350a56080403b806f0b9a072c00d801f03ae07640dd895b147a2734337911b2252290c2f285e71496282435486d1101a1b7c3de854906a2287c22b85e51496179c2d18599220a187c22584e50d8613241728154a25306ec11d81d712b6273488d81d9147a19bc51a852b0b9a072c88f9121224f1514892c72b22471fcc3de511b85d20bac88d51218b9a072c88b511ba236278a88fc55d1469446e2d282e505a1442e1a88548a2131efc3ed8792a20319ac4e6454d8da243f4122423ba212007c00d85cd039621bc8858a3d0a9a17bc2f185ed0bd6256c5218a091496273417e86a90cd61b44403880f0dce1b843e9872d0eee446c50f80b5023e02940888d5f220209342fe823aa23b0a0c15a423b8b1a1654302823b07f1446e2758a2b014a107488cc24d0b2a0fe288bc271042e091288ac14d014a04440cf511384360a0c15e510d827a045a885d10b0cde2732885ca35221629248868a430b6614b42e681cb0aba194c2a287b90dce1ebc3e987f90a7216cc35385cd0d6208b4300511188aa11ea887c4ed1455442e29685cd0396442c2a28a350aba290c886c53f10de17a40f2510b8b9a1ee43de86e70dbe203450b910b148617a42f2895b14961aa417e86d08d931aa4364510b946a1f4c3d7852d0b9a168c2cc86570aba16c429b8339067a27dc27283e1082e17fa884c86f21f5441e2678a16a20b17342cc84e30d860b9485789e2a20720243fc51018d521b4487e824aa1ff1f6c39650fd8e5a1f6c4074119816a02cc00c806d023143ee0ef85ef03c5437e02281df0bde437a153c2a700b21d0c87cc7d10ddd070e01981ff0385094e022820104a6077a243c0ed01d6192204bc5e9013a025c2e38083044216b2084c0310211120e24184870c913e0e7be8f7f06e63e0a7bec37506fe3df2875c553071643aa0e1c1b5038543de0238333074a0d92205c40b20ee0dac1b48403065a0f8283bc385070e0f82205c40b20ed43d62f683a50b5943ce0f681f31e6943ae02290ea820703a408150f182aa0b3c26385aca1df03a40a08102a1db0ea42d650eb83c6008c1b450e9870e100c22850e79f2617f47c350e5861e3d6a871c2c302a9438601780968e2f1fdc38b50db808a436a86fc1ff008a06d40f150dd84a6436286dc1e3001a01e286cc045040207923afc7f50ebd435e33990cea1ab10ec03c50d3857a067c868c7490ffa1c3a867c5f306061b5a866c2f1219702940cd50c985560ab403c50c78d5219ac17d86d0a18b431435b87f90dce1d1c3f082b50b2618ca862c5890b1a18cc15a90c38fca1fcc3a550c181ce041a857c6a905ea42bc84e50bf89b60cf432b80950a5614f43d986df217b1c843b582370b2a0f1285dc06d096542e63b785970dc61f3285bc455092a11ea85ac3af06cd42ce4048746a1631aa4141866b057a42be84986ca889f42642854449889201c422750ad88320e6c1e150ab85aa0b4c2cf90a98c761afa11bc5c3046d429e2cf82d0a14b125428550a387521322850c5c907521b1484fc6390991427635482f5029e0b7410c82b8a1370e3c34d5099a0fe1e9284bc1110331425626b908f85b6170435a508d8d52423c37387f9211a1d2436e880b0d9a1b3c31085870d61423615b86272119424e40590918ffa1d22847c6a90e8e201c15b862d0d9908de04a8236a11b0ae42c686b0a1170e442c15089834e1432843c6a90bbe085c3658597210b202c3fe87c8a1070a140f15081865a0e141a2507f9012201a83ec4c90c8e0b5a83dc09502fd41e6264845b08ba009283bc33306d915f61cd835107ed15ee2bd80770af9) (ReplayFast.packedGroup 6 0x256c51e83050cf21b5a123c5ad098e0ec41d7824705b11b9e3fc88090ee112d6296910a8477075c52482e303ae292484a823b0b5e1aa435a87f907eb1b9c40383f50969443e33385d70d9112d6354915e87e30344057423b83ae292411d895b043e0fc425a9121221e14bc3228a35147a0b6432985b905d2451a887d10f07e1091e1428246a243132c88791158b4e190c264510f83ae292411d895b043e445484188070dce443c2d985bf148627dc2f490eca22b17342ee91350b59443e16d81d714921aa43fc9132a197044414f50a986a2150a25ac4b5212b075c88d8a48896b12d41f882db03ae292411d895b043e1aa4437886d098e054c0a884eb226e287c2d686690bd2290c2d9913f22ed12d61f882db03ae292411d895b043e1aa4437886d1456441c263815302a244dc2d685cd0bde28f433384b487e3425426081d714920fc44fb84df2152273417d904a87e3075c524823b12b6087c354886f10da42a41688645050a0a1c37089cd0b5a17a42f78a43147a0fc4140866b22ee14b440586dd0fc60fbc31943f183ae29242d986a90c4a18ac1f89176a15308ec8905095847645ac4ad41d78476256c10f886f10da0bfc17282d505a218ec4e6870f1486075c84a85990b9209ac13189f701a2021404a809d015e0bec260910f1a194256172823b12b6087c17f908fa1520b42387c5c50d7d1b8e26a85c3012a42b2367c15d02de37c233fc095067a0f1211dc6a90bbe08ec8c487fb0cfe1aa43878a490d9e425451546cf8e1e292436788110dc61c4433f823b0d5213b42758a1f141202943fd908f222a0574865819ea22b0674865c11113991c3e172867e8d9f08ec2ef91668cff08ec2ef86a923061c3c36e867f221e1b3c865510f89da456a865c14d2196463c50f470fa306053411d85df0d521c3c40590cb225e1b4233fc7690ff619fc8878a4907de4632887c5af0b92171450b89f7148628d419e831d012a0f1c5048421221d19fe8c1815102a6130411d867f222a460c11d85df0d5246442f18711147a1b8c33388110da119fe8c1815102a6130411d85df0d52445433f86cf8e221b8c40886cea22b464c88a51959c8e05b47b8467fa306290c260867f222b1b0c524467fa30608ec260814d219646541668a1f10da21bc0a88153226e131436386a90b661abc3258649139a19fc88a85ed1411465650f886f139a454c0888eb6a32721b4437913721e20b8c80b5191829a432c50f85e7231f282488a89cca31b1aa42d786aea19713ac27b8a2b1412069c865518b885e10528c4c6dd10161b3a8c3c3a507c146161c88078a30708ec2ef86a910de21b488084cb2306292436788070dce1fe42e083ef0d5d460e436886f2202132c27184e51456285c4fb81a70476177c35486cf100e1b9c3d2850f0a1a106424a8a0909ee287a880d07905ae41f41429100a14f1b04361863b214d460687c8058a0f316ac111822520f11f263e487fd0ee545fe3d087458f461d128bec6e70e3945ee2e38614a2f3190416851778ba21b228bac145055d45ce2f4861a8f971f2c2cb514b875a452a8b8c5e90b5945be22d8024a2db1b743fd516b843e0bfc16a5169843e16b28a4d1490f21459e35486cea2cb01c48b1c075036145863b486dd0f4e143a8afd157139945762ee86cea2b728ac8acc4d1142d455e33586cc8f571b8c3d5515589a60ea44fb515381de047a8a8c5d1218d453e0e989cca23f125423e44b58b82447a258c4b100ea12d28a6c5df0d5219ac17c86caa297179c2d651498fe620328a3c6a90d5e151c8a2c6a90cce175c36551438a5a15228a0c52f0bda0d8c33e8558a27f151c35a513d860a1b5a89dc52f0a66078289cc6e70f8e165a89ac3ad1411440614383b122014416046815122030ebc01246e187560e9c01241d78396075c10f9104848f0a1c01241d783ae091a1e9d1231019075e37089f70b6e174435481d710de21b41d483d302a2054c89b85ad0b922924171913522021fe289bc5310a66009289ac5c9149244ce89a8a3487a71b844fb81d703960f4c17f910592b62734335910487a70ea416c86450c8e16b426489cd07a6138417d8a2b083a410a370c1d70dc144c633486c88edb1f6c3b646e1883616dc2e886e10c0a1f4c880c6e7100e420e88086c88dc30e6c20d85d104da09c44ad82ff04ce027c1fc89cd0eee19ac370880f0d9130c627383c38b921b0a18ec5b708360e6c04a83c2848f420c5048247147a14bc0eb831d043e088c8988c310cba19a42aa8363143d30c60e58c30a26321bc10281dea25f19a450f431d8a5e174435481d7039644c418e912f05a20a0432089cd0cd60bec3658807101a1b9c36f87d30e76180414f855b226544be0eb852f22621aa416d82e51492446c35a87f90dce201c1fa85d10d524404365431d83ae14bc89885d10d5209b418e82db05ca292488d86b5139a1fe433582fb0dce201c365431d939a0bec16889cd0cd60b540a681bb0c820a0429786a903ae072c43786cb101a204436f86e30e761c4414f829b225e0a842aa831d040a06840ef8267013e066a89ac6530d6144ce8978554a26316bc2da85ad074a27da897c3630222287a896c6010ff61ff43ea5083a202420a88bd07f0fa5420e174912b101e1b8439682e90ba2072c88b9120848f199c84182e92256203436f87bd048d)) (q (ReplayFast.packedGroup 6 0x1b640035191819646428e2c0cb054d1bbe02c86ef0fa21d0c151519186e646428e1c111134947060568087237f02242d651bd89363b22047c64901f2023a8ddcf6920561424817408f8b52169c04791369fcf3edc7f382931d3d46e62eb85448803034c20091b4a36f18dc31e869aa36b022405751b38082011413250fd8bbe029486390fd04991b462ed86670da146c61cd841907f1416e6e0823f1fa93f5e7eb905a8d4b3be40ac8cec8d471a8c31a86a4a35b1a54349814aa32f449429451899a1a391c0b58f7088b31164741517d87120e3c19b5125895a462278ec15702d632e2741c4ab092100560308015038939366638e0702f23dc26c7cd6318e2057c69b4d179b063a0c0c78ed88ff7136c19e87fa900f3b84745818f1b111fee7268f1d02be345a2a6c5e7085e186a219c5e70872186a1ccc5e70aee10cc30a405b80d601a4032806710e6016c81d856d073244942a647bf8ea21d548cb47478ff220243a387708a9b016c439885b00ca01a4033903b0ada01ac1cc90d7107e21e441c82ef0a991cb64048807218d1b2e83f87ae8a9b1704329883f043221e443185d70d950e6613c85e9043e0bfc86d8262848b14b42ed866f22f9016e439854d224a016c8d7881b10b620fc43c85b90ca6085c1798d8e83b70e643fd405b90e6153489286a700b6003403482e91072077c748881b10b620fc431852b0b72086c14182b503a619bc2ed874d03b61f6c424872d0f7e179c12291ad0a8945f60e98544a24b0b7c41f4d8f8bbe1b2e35386ca99c304b41534cd5a2fa1d1a358c809100e45122a6c05b00d200340ef8e910a9a46bc41c805b00d200340ef802f006600d443c866b1036216c43185df042e0be429581d31f9a3e6466f8535045e151489282448a9b016c034800d03be3a44019802f0d4e0ba41808879107219ac358881b10c6177c10b81d319c23354118854c99c3085c2ef822d0a991ac642d8069001a016c033803303be3a4418088790cd6002c08b800900ca02b417486a70b72194c40d88630bbe074c6c78ce10fb620043584ce1842e14ac01780350e5a1efc1228545045e14d467051a98ca616e479ac6a70d613a4629791a89b1f3e5c7488d8f061a062479a51af8ce63f028d6c55b04da185a7d0cfa11d260a4c7cb47238fb61c8a8d5c15f17b537fe7688e0102be3302359c6a70d6532fe7678cbf02be37fa8d4c56d0cea464a774cee91c3a055c7a151a784da09128d2ce152347334c8d0c15f1dc5467e2b691038bc6185a365c6b122061b2a3bbc7db0eed46768cd8cc502be3b528cdc15702d632c27ebcfd70a8241428ccc6ab04360bac15a519790264512893c5a50c35430e86186328497176c33781d3224e092a393c8090e4d3f0e0f58c1c9f83179436b4f95806600d47ca8fc30a6a3f028c9c5e30aad40ee2f482790c2d1ef63de87f30ee91fae81d85351f591ed63ed87b48ddb1fac3768058a32310ac89ed13d00b1463e3d987f30ffd463609d8078a2b3456c8ac869ea31312bc03c5159828a45623f1c7fd0fc618ca8c1c4af22f3111c03c473b8fe61cea3f2c7f30fca18ca3cec7eb0f391bd63fa86f4a2c321bc3a6515f8cda11ec8848542a2b7051c8acc0db00f11e1606e807888df1e14237490d921a243c03c4739a1221ce28aac4a521f3016487c879ea27b44f4376514f885a44fe3ce913d8fd61dfa89ac3150c2d44ce0698078a25f052403c512184f20c9288ec27d04f601e288dc5e904cd0cd622b833506c91b8614382850dc1432e2f9913ca10b19e42f586d6a1071aac17791568f2319c486543c1a2f21b5a123c7f30f2108ee12389e30b3e08ea123c247149217244fb83c10b220e6c50484f7143e13ec52587c78cd242ba1e0c2471492086451a852b0b9227dc2e28a430d5616bc8418a090ba6106c2cb87c710121ebc3b387d30c0a285c32b833d0a7a08bc1e05083848e292410c8a350a56171452186ab0b5e13ec52585d10b2e4214841510b8ba6106c2cb87c907ed1de63d68778a20f037c03c50a78eaa1d42437c7db0f7d091e43788090ff2446c123486f85be1d1c43750958d560bbc88e486f843227343b8c6ab05060bb415a46e78506273236fc52b0f5e1d9c29e8233078d1b2e40387470c5b1aa4365862d05691b7685987f8848f1aac2d782df0d6908ee11d8a4b09de28ac8ac82468a9344dc2d64247848e2924437886d0a9212fc26382e5220115262a48247149208ec52584fb141213bc51581a70dbe290c20e86dc8dbf17942d686370c7a301435f830d0dad1b7611d8a4b09de28ac1238a49034e143c3d386dd0ed213ec504831d13ee139418082e5214d15261238a490476292c27d8a0909de28ac2e485c50a9227dc52181a709aa458418e43998ffa1e9a123c23b149613bc5158399048e441c11d8a4b09de28ac27d8a090a9216bc3538a350ca61abc3fd86dd0f4e069c2874549883a106452185c713ed0e6611d8a4b09f2287c27d8a0910de14bc2988a3d06da0d4462942478ee208ec52584f9143e13ec50484ef145621bc436824712b602941cc85ad0bca17ac5218a3d083a14b41a8866d07f61dd436f87bd229e15221ccc6a70476292c27d8a0909de28ac437886d0732455425f84c7075244044fb82db0b7e106435a86e707f1091e18285f3048d1dc611d8a4b09f628242e685e10bb2) (ReplayFast.packedGroup 6 0x4a3a954c06d02094a9e94f89caa5434a8450a52a59322272a951c5ed0cfa0d8c2aa52a18cae28ca94fc2fb0f9d496e17e86cca4b30c04172925924b61afa94ec6610fc94a6e06d81b0a53327d48d88a06a52f0cf429e529593ea10645035293858e1922948c1d30f21165e052839b049a07642cb528f8d5e151c366528d8cfa1922945c07d00494a2633a8558a50f195450a4991a18e4a142ef8990a50b177486352838222125c23e528182220d44240527f8cde19c45b2527d870210a293dc2ed15b143162f090c4a4f3089416a527784320b7c3b85275814a178412452738306061c75a527184720bdc0e990491faa0794937c07700e612ea936c1d31fa946c605285e1236149ae91b847ca4d30444338911f88aa447a933c283056d499609e811ca4c703541f25261948a0b844f0525f8406079292ec06f00e606c292dc5990b3e0f0292cc6350c761b5c2d282d0a4af0b8c5225255828a06c403782ae8a93054c0a882cf0a91494e0368452a4a3053c15b524f8272045a926c219057144f60ed850c885344f4214524b901645b435752498b72194c3575247810e02d2922c08121c1490e384817e8f4f195433484950f4e1432920c331068548fe17f9208a293452423e47a78f4e1e948b6907f0d5e161c364523d8a8e3cd20dbc1b7038948ee19683648a17142c40152399e6a1b7415b47898b76125432b8455099a0cf423583bd0eda1e2291bc7950c6548d627391f4a46717ac33c85590aaa08142c2523183063aea917c303210948b67c38f8107e63632915c20503bd48a60dd81dea44f0cfc3a98058a44b202420a52239f1a3e0423c8e8ea44345b43c7521f810a02b290ec65923360e5c34f521b81de486609d8116a42f00841b35215835e4322909c2110afd4846327855f0d11483e1088582a41b3af40ca903c843b099c134821d03c5482e0a08104a413087c16852078512481600d8154a407021405a5201890e04128ffcf931f1a1a147b047378dd61cdc13951fd8abe460e2dd9182a3f73aec23c9048a3f30cf482c51f789c61af28fac5c90d7947ce04283f0a3e3021405751ef84ee09d403c507b834e41ea8f6c53723d711ac3c587b6a3d3134c8f3c5bf0d5d479632a84cf23c7170435751e18b92139435e51df8cf6433a2bec4190af9477610d82e10d6e1b7415c51db81a602ca8ecc5c90d7d475e06e81b08a171eac28551cb899e42928e0cd8d031635828dcc1f9054d466e32c869ca32303bc08b51478b82451a8c1c33d0a6d457e2dc86b6a2af086c15e5113840e0712885c20f0b0543f6107857ea1cb034405950c5842e1f2a050c0a12189438e7f0854120c5434e1968368a18b1b6436d50bf892e1a1a844c495211142c601f91908dbf16f436f50a98736442a78ec6ab21a53a0e35390c4901301048e047fd8a5a457a3fbc4452305025e01780968feb0bdc87e424b8a5a092a3f9c66d2151102e023840a8fe3170c85f47e985de42c22bec5d90af91f9e35491ca8da314b48dc44598d521b4208ac11508b11f860b78f1c8fb705b48cd47d98cee3a0a08cc04302311f4617591128f9f1aa48ab47b9862243923d8c07f21c50ae635582b88a6f14ac29b45438a5a150a0e0c02b03810cfe016833e868300b41a041138076044a080c0290201029e01c80a683ab00f40ea4355807e0d521abc03f06ad0d4e01f83528d9b1aa436645458a5a151238fc7fd0e3d1da63fe87688f5b1ff43d846f390121bca3c6c8090f711e06404878c8e1b2024386475b8fa21d6a39ac7d10e691d8e3e887808eab1f443b1473f8eaa1cfa389c7550e251c2e3aa870a8f2b1eb43ca478b8f5a1e2a3b7c7ad0edd1c463d687108e131eb438447cb8fb61f2a3e2c7db0fb11ece3f987f08f0f1fcc3c3475d8fe61eca3a9c7530eb91e0e3a987828ecb1d4c3b247a38f461f1239bc7a30e6d1c663d187188eb31fdc3ac46d98fea1b6238dc7f50e3518ce3f486328f9b1f9c31946f38fc218ca2cbc7cf0b2d1bc63e6859680b31bcc02c46eb8de20162374c6eb00b11b6e3748058800f1b6c00347518ea21d548eac81322514576354915c856b1aac15a42bd8d560af215bc6ab056d0aee35582ba8d5f1a9c35746b78d4e1ada35ac6a70d6914e629585388a7714ac29d453d8a5614f285ac047216946d602091b4a2fb14c48be510d808644321f8c04107e1464e29791928a9b171c2a64335808e0cd2372c0450dc9437e0ff90dea1f7011487d51d381ae43828a9c04322a544c62ee9130a1df00c487750eb840a43aa081c0310205474603f90e083bf01140ef41e1808a07820f1c04503c5079e02281e686d3011c1b4436d808e0db21b3c04706cd0d96023836486d7011c1b541e5808a0792850c4e52141026e017809a837f14cc0df43378a620cda083c031020d02c602080b0816b010405a45598a5e1562860c0312181046e021811a823f010c08f411d80860472059c041016502b602080ac815f01040574099805e026204ec02f013904160188104822f010c08b45578a5e155a2aac52f0aa9072601981c8838b00cc0e241c78066071a1a1c03506850d1e01a8346868b00d41a24349806a0d22200c041080100560198014a277011489d5081806a42028e7c06f0afd1f263e48596a39b08c41168cdaa3970bf436851c98936374a8e3c3ad0829369e1a88da68db3))) (q (q (ReplayFast.packedGroup 6 0x2f829c0c0c101922e629bfc3db068d4df6008805d01314dee03e80b0985f4dec61781ed18394dee0fd81f118214d861c49360a6f32f042848bbe969704fc0844b478e121d3a576cb470aba2d2a575caf115da157c575537781d2041a9bac55d14854dce2998208a6e34dbc5b4856716e14dbe2af856316d54db600c809897f314d45fc536b803204129b4c63d0c8614bc298849108060d9a61ccc6d18ca1a1461c5367841607128f6c5bb067a47b29b2cc4908ce31929b1c53106894d862978531090a0da29afcc6518ba1424602535d879e4d6e1c68342a6b31574636535785262f2a9a3c031268d4d560a08108a6a7202c84882b6a6a314bc03180610afd4d3e9a78b9d02d62f0a9a7c16f02e62e129a4cc6702ba4d229a6c1e304c54b8e06c92e2a6970364225420984120712858c3f321614d265f58c6702de05cc5e28b9f268f03a403f9136a68b14bc9a1c07500e615fa9a0c3950c2643e606f8450a1d7174432f912890bb00ec42e8d609b8b43e424f4d938b32167c133485d807e372c246885c8eb71d6c3cf485d807e372c01e8da121d6375c8408dc50386364c29a885ca67f4bd408b533da5ea047a99dc20303c504de0738137023533761218fb69943337414c8ca0a6730a1411182d09f2f156491585549d273e8c7cb82991d254cde0a99278a66b050c08152fd8c9e4bf2986c67326194cce06e80df0645498e06e9262a663171c22180d507cd4cbe2e3842f082a4bcc1f3532d819e487a995c6110c1616b2994c61d06361a8a993d0c900f215e435153258cd644a2991c5e30ada1852990c5e526194c7e91e86c8a63b4c7435184ad095e187e88e861d8c3e166430e531d888e146c22290c90d451fce29687f2a637196438753198c8e12f4262907905b14c5e32c91e0a62b04ec08e53138f1a1fe2988c4c522014c3e2b38686a1eb14bc87a530d86021b5a3f7c7ef0a714c2e33e8554a6131a1423547cd8f961f32983c537077a4c163b787b6a1370d241c8909a8c43082c0e4447d87220d2214ec6270c421894325873b048e0a7423e82a109261a7a981c3510ff91f763b787dca60317442da84210bfd425e17d9096a5ff4bfc26e894ea5ff16cc17186b48fab1eb43ea52fd8ace14da3f7c7ad0fdd4bee2ae8536a5f3115c324496585de2592914c4cf0e7f195435746fb848a074c3e1873f053d15d62ba92290ab11a3688680f101e6015e349868d0c91015602a8057054a1bec08052f782364bd607980f10c914bce03e80cd21c14bc62cc85a307c94a262bf92890b090fae1f5859d07c54bbe1ef83cd0b594bb6142822305ad1bee3a286faa5d704fc08252e9872a114c30686070b591c0e3b287028e2b119c195833e83ab075438a52e781be114a972c06d0971438e8719072a5c70f5422952e181b2114296fc38b06d54b762cc85a307cd4b6e0a384b8a5b301dc0378450a5af03bc886512d8b6644b296ac3770dd94b4e08891c31d914b461e483d70b594b3e0fa802b0076049c8c052cd84220e5c34c85848e3721bc3e641d58e360752965c0f50c9107fe0ff81dea5931a6415752c780fe0262053c32d068901ee03d80a6a58b01f406680ae8c5b41fc859862ca5871f2c3a6880f0c5944b689686aea583195426786b2a30b00d48c24005a302016437f8765022600141a947ed8de61fb295fd18f0a6d313605e80bb1ea9306606480bf1af51e8e1bf8c588dd7313460c854118c115ae37587a30ad54a962e086551e694a1e10d8248a4ff16e48ee50d3870a434a938c7b31019496e1a283e0a27b00d401783e4a23f0bc410d90cd21a20ae284cd1671337426428746e583a61fd2311c2fb1395163e26086e50b1e138c27286229323050c084462385ca272c8b58a471452188c27b8a150cd62874088911f048e2564406925a8f4f051c25980710361188e4c8880f0eee49fa2c7c4c10dca1e9c27084ed09d6291c52286a90996188c16d92870b821adc3fc907f13360bfc10f82d913960a043359285218e2c8458d858f08aa1bca4cdd07f2549188e354916b13962644407880b22da0b8c26585c10d6e188c32a899b16362bbc1cd90c48f4f2914938913d1452069c2658a1d0f4e2852938d13d24e2132c16d8a45250e1acc953c7f920fe4a9a94cc5c1251d49c689e84c109ee49c293fd29912b149c68b589cb099629144c8880b22da4ae450a52379d02328c910c0d50139470e09c811ca27b1b9452350cb819e02ca74bc5ed0b593606066809c966b177c89446e5a4b21b924dac18f1b011e062cf82d68dcb13bc51481a7098213e452289cb09962cd408886710f020c0484286e5136a2d243208673093649c416c821f13352cd627c8a4509962cd41808655136a478c24e913c96cf1eac28649b58982272c27c908524fe132c372867316ce2d3c95c81112442447a372c9cb210a49fc35390cb0dae169416c8281250e1b9417b899b134a470c4da8455223e14b491b46e58dae169416c8287023e432c84286e5139628740888e9712b2074c51d4781892a1e0488f52bd860a087c865864105b14ae617192b8a577115494152b98caa1aca95bc2d305aa19042d286d6a52f16ec94b52b5a3024ad2366c65f0d994ad63cf84a0a5674ac459a849d16cd4ac624d8495169d4abe077811a8f0314343c087a495672acc20c8aa4a55b169416c52ab8cbe) (ReplayFast.packedGroup 6 0x35060d08d4298ef0cd45a093d90752459426581a1019e31dc0558d41029a350e27b8b33241a29d26a0c3a90992102422d834527ad31de8f883e3a2e2132219ad3d90752132c27d833509920f8c4ca93dd0be60c0c27d8b19075213e49978b3322ca49741e08abb0a220b841b29085167629d410e835102220c6475643c18be60c0c10f826706320f021f1c4cb09f62c641d484f9265e2ccc4798239014a480c63b83e31a6531de26583a909f22ccc3d3932f09f62c6411c92031a8202940a688e311ca06840bc817b223e2aec0a98151226e350c99885c70bca16b416490e118ed350e1808b19014a2ccc47188e522ca2cf48b18d4318ee354499c80d508f200949eb832d1b61350e1808b1916660c648428b3b06d609c46d34d41814a356c1f1c11114e90cd626593d909f62c641d484f90f4e2ccc47988e508b613141f1806d066a0d449f88b3b27e6265405980a51a86058c6b9433589964f641d488e508b60f8c036916509f60cd4262863f163223cc6a090cf1329350611c80a5016635bc0b18d40a7e3132c1d488e508b60f8c03684c509f62c6427c932f166623cc23c835116764fcc4ca80b3014a4fc29f9d165066a18fc18190d71f8248ca9f8cd3302c635229f7c2fd014a34fa9f6d1d107cd4fae05393e4a12f425c3898813218d4fa61eb807f222a45fa9f3c56d0d450f8e8b2925d03624e9c06e834507c54f9626e8a2c814f13440534dc99b92066a9f1c13923214bee2d892faa7c314c403a8344a7bb033c8f8532f827203ce07992af0991029e26b80a6a41b4a7c84b8dc98e22204263ec279223523ce09f8105020603b426440a78996068426a8af3075223cc17483131b922d5c0538b510b8e153458e85dd22e213240a68c7d2252197c3338b55233e2d3263ec54d163a0ba4405881121221c440cd80a518fa267a8b8c45709fd3726180830314f62afc4cf86ab029e1f443a7871109f6433458e4511803a008422d819982aa1322053c8f3061a0ba426a8af30752132c2e89167101e204487f87ab0e2237244cf8199036201c406780dd01aa0f8c96e80a7082a09c410b9275163906660d0806d028e04fc09c91710332140c72d817b205d0666288920d03323ac427b8403166e11e4813419982d205ec0cc84f708062cdc23c8e52a41b40ac0bd8e56a2e3267c2fb8b1d22c602cc793c41d1e4d372647982e90ba2459c405909118fb0bfc90648f389aa2bcc1d484cb034223cc264814d1b922d5c63e850322e213dc58e8a7b250a0bec405881121221c440cd809f014a267c997916320854cbe2f4827904ce087c906d09d157d45c68b88b37029a06849064c7d9b922d5c63e84f70f4e4f744cf82fd209141de2f3842f265e0f8483b80a6a7bb132c26a8af3075223cc63e84f7166e37245ab84c90bea4f745a885c7085e09e430d53dd8cd205340d09177241b2044388909714f531f66e48b570996135457983a911e613240d084ff163a31f45a8841d0a221e9483f9171a53e29ea63ecb1d0752132c99885c7036201d40a3813f027231f403f808b010a0f9c906936922e2267a63ecb1d015e48344cf82790bd2099c2d48c7ca41b029417e8dba98fb16b463e80a5133e438410f8abf05ea39140bc8d0a98fb350c0bc90e118f9372626584d515e60ea447984c909f213ec59b87a7163a4f749f08fc1266217942e3863d0cf216b45a6840b22a6022c1a880af241a37229f0cb1d16a2458c20e906aa7bf03548e853dd899613ec58e84d515e60ea447984f9166e1324281849b16aa435c8d79203133e458c793c0a51b9d23ce47a88f30c7e115c59b87a727ba2d5c27d8fc1163a2d4420e84c526322afc0a791631e263c9c178849b133e435c5aa516381ba458c22853dd91ea23cc98c8abf029e0bd42628f1aa7b7193498f53d989be137457453d7a1c20faa3fec3510abe1ff2965d1810f3e128a07bc0f725954f561c48078a7a719dc85d53d188224b129c1c0d927054f3e20480d3015d148e29193cd828e12ea381c1130e060d5a9e5c147274d4f2600c90e0a5931d6c24f414982924b229e3c55303c54f161c88344a7870e2c1b453c187b602629dfc1490d320e5c25b53bd81aa02629ddc0d521c14ee61088078a76f02cc18184fea76b435c27f47018e8a1c0296ac03f25a94ece004801100f14ec6036807109754ebe1c980dd08954eb628f83ff26951f8e3f187bb2285489e01f832b244d4eae2f68556a2ff020404185ac894b12948bf82a886ab0cac2a08354a75304f495753a7805e035403c476186e20cac1a9833f0eb21d829d2c331068d094612882590b594e8e036807508a2171c22553a18a3206c2245c075020903ce24580f302354e7e20691b481630dac1b68071003a02c29cec14302094e6e2088364a17701c485d539983d606cc0e04755882247c2001c7552302000c1a9539788a2112c9cac5c707d1320e12a81e1003602c23edc7db1906056c6474b93972605c40ad8b88a72711e45eb47ad8f5a1eea9c8c085226d4e3e5f3850917c94e3605d8bac9f872ed40978bfe9687158c5a14b0f8aba2c3a606c52f146228d42b18a3283e307c47e18c0ca71704cc0958bc097c3033403e80ac97272f840ac8b92a71314cc8895387819602f45d65385a6ea28f29c1c3d5013107c60fb81f1180d2eee5dd816d02b62eca5ddcbbb02ae)) (q (ReplayFast.packedGroup 6 0x136c5815489844e16b27a9c63105690d8e1b18f969b4b3d4c75081891b49521e2e2948520460cf4512548588fa0d241c68614a9073974838846720b152062ee90aea8ff3e3476481831e5d51f62ef85dd131d45a62f49168a8f740bc81184671c7d51e62f99168a26f054c0a89136a8ef3e4472e816b1a5d51d621e8344a23f053c88f5473859216b223dca1b1402289c22a84970cc611ea89ec06b006a00bc0329397227951262e3842f289151c66de8eb703123dc2a37c42f074a0f92a36c38d069132a60bb8ca886c30d847cb4719a25e0e5c38c546b8bd61552a34c38f069142e685c83bca8cf194419e91eb217d519606788088fbb1f7430254638736515223dc35108f5518621f85c709c2517e1d483e6a613460c19e9308a53b14b494e544b87ce512c1f44e8385061954741462f87064b2a2c9c5930c5e0ad2741c4551d05517633a85549d0719c474152fd8d0e117c97e4661808a011c2ac45458b9e158c3308544a8b7158c3308688a8b301b49b64487890e041aa2bc4671f1114de2de85368c6711ac3c58632a8ab14b42ec87caa8a7176489c4cf58ca233d2780c6511e0142fe19e92fc99eb198c85f4cf399ea0ed4679545180ea1c660398584800f1c64003544f8bd619e42ab52878fa61c9c943544d803a00840aa544b88760d12a24c3a507cd1f5619e87d4a1db171c8765447812a170c11a544587360f12a21ce231de2057c67254419c7634040b58f66a87f170c3e5543d82ee05e47b3543b843e0b525c0c56717013bde7128ef702be33aa1eec3cb07ba16b2a1cc7c50c0950de8bf80988fab16c42b392fd0faa1802a1ac0d7013950a62cc85a307c146261c783449c6338c4a14816f231150ce2ea8600a86319d42ab542f9b663d9c0c48eae865f0cbc1a1542d8042041aa15d17f23a54626a1481631da139368c48e4d02de05cc64854299bd605747004f018cc6125c3454e319eb238940ab8ef699ef38c4780815f19ed0d8602383610049509e10181e0a84b03648e8542384c6066c2fa91f0a44b16942d485ab2449508632382c7099145be16c864901ee054c8b7541f8b6e08d23f1c6710a5a0d443f1863305321e54240514390de450aa0ecd051e1a506e03f809aa83343fc39e54179f5a08cc6885415830a36d2a09c3a90b8e1522a08c26d0c3914e62dc86530a71435629788e9226d3cd622090d48e8f1d1c79a540f8b8a3f0431a86bea81b19cc36b540b8abe0912a04c38b06c9501e79a8547253d37262ef80a51b9244a2a02c6c30d82166431a86d6a80749c4875523da47a44a28bcc44522f150062ae82449687159c5a145978bc2165a3f1c52d0fc5492e2d9924aa7eb16cc9fa400186ea00026a1c37b1a85489e1b89226800700fc00145758c8215d2941c671250541ee26a907aa15316d485447518cd61d429fcc06d02051d6e1ba875a8df719bc37d5311897a4c4295dc67125754fde14193f8a7d317ac9fb53258ba24c923c2c0430f094eb61ea93e886ab0df41aa4511875e14421e4c3c92759320e0688c828e2b0dd438a52118cc248429ffc38f096d4ff620491da829308440a453fb87220d0a9e3c205278d4ebe29393aea5fb16c497e47f38bb21fca03dc0b900f54ae626e92b8989b02fc6264c1981963062368c6670da1045633b81148fa31aac3e8537b827e040a42ec03910b90336066937aa4770e3c9b150df870a48ea0dac1b521bd1d46177875121294fe610c82ef05694fde33c8f96a497492c99253f5a47a4c929f9c5bd16714fc627286c2a7df09342ca83fca25f0e5c25d420d841a44ba8dfc20f0b091d6e094832b08f20d043ad84a09aa3140c6a846ff86fe032c36d46ed81b20272002c38708060daa000c03f08f2001400180010dfe044a12fc03b02521bb2110c22104be46fa9f6c0d3081247c29f5c5f508294f6e09a86eca5cb035c8e852c981a2487a919d2330af5499e00b8344811b023404585aca2e3037c107861304fd458e06e845283ff06d40ff4ead881236c6069844a9b4f179c1d28d6f8b8e16b23c2c1390f091ce6141829f0e720ad26a8c37908c60ed46a1d2c9067d350633d8fc098ef0944599c0d110110ef61cd83bc894b196491a43358c7218fc34f4269870e0d9a130c07125c9066e13485a504c1029e36086c30cb208ea02ac4cb014e4fac59f93d9075223cc19a8b4118ee265417e805503362c641f19203014a4fbc0bc93df18f1066e05393eb167e31dc4ca8055066a2d0417e84cb27b20ea447981a109ee2ccc9978a75241a04440b18de080ab0cd45a085df09964f641d488f303420c3418983110336153459e85b309ee2ccc3d3932f0cd235047f690051c7e4f6c8178eb103f204d407284a5022201526a0c1691aa1066e5a085df05fa132c58c83e3014a05340cd87131026459a63bd3eb014e2cfc19a8b4127b20ea42658d41163217741f1814d18ee0ba417f8a751576431c170880b2122499a63bc0a727d62cfc63b93d90752238c47284cb1ade04e405393eb167e0cd45a084cb27b20ea463b8d4107c613fc4798a750cd60bec6a18319203605ec7254d4391ca238c6b7814700da364c9f68b190bba45948b193690bd216b410f8d429adf459492e81b1274e47bc06e8d9307cd354684b8a749a830ea447188e51aa213246a0814f15760bfc98c4d51829a35026a1d0af1575) (q (ReplayFast.packedGroup 6 0x28b48a1c28305c2053c2dc92388f5b502c3d691fc86c719f41b146dd8dba0ad2847c2df24ee1b7636e86b688f7022c174847b211d44f62ce84c8a11f4aec5af4b71a57611ee1239496812f17449fa408b938a022c04b9259145a025c27c84fb16e211ec6dbc7ff257111ee123847a96e3421404b4b5b8b661aba2cbc2f70a5a165a04bc097145d0b16036827e812f0b140458b5b012e28a44a9866516ba52bc512409781160b945ad82fb011648fc140809696b70b9499c85c5211e071c112821f12a60be480d8fad282e08b48e98ff0858b28bc6db82c5291613a44a982f920950b16517913d01162d6c5178db70d02196c5b882fb206e31142f18c41058a43b25adca2f1b6e44f45ad8b709b6f022c10f8db7291613a489e82790bd2098c1339001038636047d9cfb3045e34ba6dbc08b1b6e44f632882fb212728b4a628a28a0ef05140d84db784f236da823c6650ffe1fe4123907f16ba4aec4d150378cca19449f2903716ba202c8b691e3145940de4d789ad05f6451a5b8cb71206e522a5b8c66516e140de26583a90b8e41dc27f4db78b8e0ea410f85e92366098c8b485330a5e19140f182d900d244da5adc3a90b8e19940459339266e40dc5ad8b7192a62d74405916d145a49245124b5b8752171c33284cb16e213dc1f18b5d227a0544407886f1b6e178c5ad5037a47e19148b44db796e213745b6940b16e52dc626e89ae96bb0be459a4b5b8cfa0d82045c08b13892a2e22a849728cd022e5128b5b13b62a2c04586810ace28bc842857b05da41325adca8b0116276c3408b79210a13e42bd8b7109622d749b7849705da411a545c08b13b62d6c8498a8a9883115c9464b5b93b60bbc0458a2921d62b2e4059091052b0b749fb409794522894a5590ea811727144ed8295012e2b2c5178d4105da022a565d1e1145e18d47e04097938a276c177809716b6022e04586810962286c5138a251596125c2af847d208d2d6e34080970962276c17782830cbe022c14a86ab075213948f094a90c720b6c264814d056e1d2c8538c4110262d6c2eb9128988708643a847fd83a61d2c39d829a812f0a544ed865f012e0bbc0458a27144a27bc2eb91fd0f5e1f3683f9128812f115c17782830b8a0ea427291e1295213dc264863705b6053428882b7012e429ca3e91d48117421451789c50116178c29782950b8a1f341d685ad0ffa276c17782950b8a5214565c6810962286c4f78a25092e0cf481b47fd89ca1534a24827d24891f3604582950b8a276c3fe8681159609e4a3e82830cbe194450d8a0108aa1f323fec681011612c44ed82ef0506197c2f1852f052a1aac27290ed2952085416d90950e96429c6208813294e2c7a3e6c6ab12a628944f7821b0b7a14ac1cd87cc8117115c3fe89db0bc614bc14a85c50d0213dc045948515962ccc50082ef12a628944f780a5067a36da565c5e30c2e186c2b785711596112a045c5e30a5e0ea427290ed0992022c1138b61803e05523fec2950d02171413c85e30c3640ec2b88acb0b8a40ec2b785e304f2186c27b87fd08952b2e03680dd055e0c923fec52f0b8a0ea42728511012d0a56621829522862b2c1768a7d08aa125c84284fb151229ac2ec87fd150d2b2e5658681228612c435586510cca0a0c1778b7b16c2115424b8c6398c61f943ff92a4a28713e41768acb85ea2a3a14acc43159e0a54a5047e3885e45ea14ac6a709f22b0422a8a510cca194484284fb15962abc2ec83510fc64a0c14a91430f2552865288c4305f62b42621c6812982310c27c84b1294213e4a5f4c43a982310ca6394bfa97e530aa62c4dd2991310ea608c43299e2a32621d4c129962dec6218b730fd3175c0a782190fd1310e141866518862ddc87594ab16d945863e891610489310e54685e30a5e5314a688b0309d2310c27b8b2b0bba44a4a5e880ea9a3178c29790ed042a053c3f485dd09ee2caaa62c4570996522c27b83a921da2caca6284c8a97f0a0ca5f54cf8ca2532c547949d0cbe1fe483f91290bba13dc53554cb8ca20a0c170949d0ff242cc92854c18ca22b3c26e94cb1596533c56884f92981533e8a38acea99729448428ad1299653363fc907f0f9d532e95c8ace8dcb085c37254c78d02531aa64c5d12495531e25894a09883194462054c58bba053410a87e88b2f074c2cb54a1a94229f2a61c68116be12c4a5054c18d0212c4a508ac0a5fb19442b392fca97f086416f92a50dba0ad2a5ec6ab043250fe1cd943e9883115424b8c410fc947f632891fca97708140f254b98cbe45da84ec9db24b228ba378c5bd0de1424e17a909d212643aaa5bc52f0af631b29dec07f2779025e13c85e92076186c9e28443012e0fa2a08c095067a16f43da876d0e46460c1e394470ab6105ca0854b584f245caa59c1571cb552c6046815488df194422a84970de611baa57c5670b62174440787c512a609c430054ad8ec6109aa55c5670a56197c3548651101e20343da87b325fa1f92a54c5c50d85529e2ee9128a94b09e40cd54a38abe33d2a4ec4dd2939528624b9048a8a714b4a29549f8ace2da2a4ec2e10d654a9616f92a499070804641549b819e02baa4cc20104fd524ea4989eea3cf13648f35497901a1f3aa4ad02f20661a1480254939452106c50054918136506c04184c8a91f1bb4a1a861aa91b171435e548ba7b2) (ReplayFast.packedGroup 6 0x2946b054038cbe500c74154c5a31e4342a61c4cb249129d655d891b14e9530604a8d2ea97f12741d14af3923629920eac1d515e543162de90c4a97317742ef8974a4e3197ca5c92711d05459e26b92488a8f151c8b342b985e20ae2a50c4d92572528440054af89c20f82a55c519099108ae3b6839b045640daa53c595045552861719410a93b137426f8af0a92f119c71a548b8ab21602861c33d0b7613348615487899a521622a849508d54b0e35485dd07364b0a861c41921714256354828321864252a37c2fb299151ae04a8d1aa45317448b351cb88aa125493541db883a48a40ed91caa4d71aac14181110ce249aa78ec1111e39519e06f844ca87f1364847918f0d6d0d7e1af8f96a87b09fc19254138bd243b29fac5b324514fc62e384e8a7cb183c2d653b98a3244029b7c029005a11ca989c1d305c63f2a5a7c5c722d12d262f986d6968b138485146af8a8e4b022a2c5b30a8a4c4c3574b43968a2d3c2af8b4895db2d0c5764b7f8ac615745bf422b84560f123c4c41907361e228fbc65923ed4c3e210844ea61706346ea52fd87e63b1295dc39527714a9685d8afca53319a48bb50f5a1ea093e10081b9049e077a1fec77707f9130e2618648a52f047408b867725e94a3e32c86bca51b3dec7c684671c294a0e14382d88df31be4080527f81360274a0d94352442006403681051c6142f604a85c3217949461d2842f07c1490e04d941b044a0b5a8fec01925510aee2e382ba838307ac0e051e782d650f28f1c669294d460e32b9296a1a319548f350938b8e51ba847c6572305318e2e386168ffb0a0c3fe909c8f2f07643cb4afd8726112a4fcc67928d51fb60d3814f0fa2434486642bb887e186a045c2bb0116318a332c4db09ba27e2045c91b0576022c277865189b627ea237c4dd09b62bf2045c46f0116134415d446f89de0aec631908f092e1154328891b0cca0a0c3558a390fda14ac3e7846f12bd318e268808a89cf044475d42bb89ce022c24e8681057612c4631907098d306e40f34c638982053c797446f85d611ba273c4ef23fa490c27386511236199414186ab2125139e15d86510cca1a0414186ab2486139c63484b118c531a632884e70cca1aac141949d0ffe1f942708c6889cf139c48d8a4c89cf490c15d868109ce12c4272907089cf478c328891b0cca0a0c35587cf1862139c16d8c690fca1d2c84e895ea487125c8474513834e144a91cc15f1a59478e8f191fd88aa423a8f1d08f092e194448d866505061aac3f6508f8576246c51142bd85060bb40c182bc8dbf170484743bd867a0ef215dc6df05752d9e2318e4e968f053c8c98b4720f50aee14184eb011612740a781a704320b7415d8b670e9d4666036844a8a47459429146df89a21b7a85cc39b21710ef620c83bca3270a0c1769250a28f174c20e85fe87f70bac4af434b8bd6155ca3581cb069609341fd91438ef21cba875cf6f031236ea84ec2832331424e51c863313f51fb65238a390a561fb474150878bce1052841c4210b6a1812823c5d10bfd40de2ee943e800f00ac00393989d07193c9874adf883a108456f4db7884227a248dc2dd12351f3e21f87ce83ab106c58e41c1836607540e04c4189c6283a3f1c5e70fc5246e48d908296bb171481d475184321d4248dc80b21224fda48cc7f5064d1d462e88750922f16742d18616922b490c3a747f580de01b415747cf8b8e52d23d6ccd504691df60b28cd28dbf13ac1d14253864e094c19046d9887e18721adc56f0cfa178c1ad85548c6714ac19e863288f7381c0ba8e348747022c4e243a1901645b495c42958b924fc2137c7b30ca214ac14a41cf898e1522045c1cf01160e84137808b07460c1c4a98a2501160ba4295847b0d5611bc27c8a1a88f7073c84e43a3839e022c1818a2e84df073c045826f07430c045174295a5fa1f92137c08b04de0c0c27c829509ba022c18182e90ca20e84170814f1d062d6493f89a287432b046db824725750a5604582e916da2b3c4d78b5f0a561aac237426f839e022c174865115a22dbc8a18b7a839f073c137808b05fe0ba414a85c507410a5614a826f01160bfc17483a194522894a5790ea867714bc6204295839e09bc17294a909ca09bc04582ff0cca0a545ae8952852b073c13782e52952022c17f880f0f6a41fc265865112a628944f7833d0f5a460c513855b0bc61854a4384170dbd09be04582e90f9e202c848829513b5073e04582e90ca2424c045826f05fe073ca4586650ca20cec8f18b03135e11ec2ef8b5d101e1ed43bb886f09ee2cac052839b07fa0d2c5b686512816460c5b9855b0bc64c2a19dc66501160ba43fc904720fe44a427b947c84df09bc567866508f613dca408b2a84df073c04582e90ca2522ca6691e70d660b8455041cfa3fa022c8a382ff039e0b0481b852f0bc643b20e7c52b076617dc332808b05d2194491c8919122a246c48b89af08f6177c5ae880f0f6a43fc3bb886f28162dcc29785e30cfa13dca0990ed16564bb410a8225014a1fd493a85bd210e3e5c1b081cb039e09bc1d083a30696038c8c986d907f6156c3be8537067610b291cc5b90cca022c174865109ba4a3a8a3d14723fb2db4332808b0ca20ba426e929888df086c14186650ca211543f2874b0fa20ad40b4816108dd475622a87e4a28f022c174865113b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2f965df810317c94e3e3bf8c4917864d749c793792a5705ac3bf538f8efe31245e1935d26c601d40818159271d2f0e624952b178546161089184aa332e349b98b9097873124298859b1786169ca8c53e18192031c9c6935918552f0e62493e126c601c43bf91d12aaa2fa40ab8bc2aaab05740b78bb298bf317c0b78bc0a7c34f840819114aaa714bc2b3856312414f869f08c48aaa30dfc213913f093d4e4e23c8dc4982f00fc01e8c1697ab2f546274c37826230da9c6c0c927192ce659d855f16714e161d18a0e986b31849c98c50979f304c5e78c34981b14bc6069385184a159c51d554787660d1a591c2dd13751dfe3bf8c0518922c8c62495510a322ec4979859b0b4e551a9c2c52f270a30329b8d37114555546a958c48aa9f31641f98c50aa9b14bcaa653db86ea4f6aaa6c61321f9551e1f3954697ab317c23c8bd4aa9711542384b2d93aa0b7c505477f9892169c321877f2a9a552c5964f7d8a624dfa596cbdb0072027c31e85a10b4e14c431b8b8b004e46ac0b380b9247630045ff935d070a4d547be8bfd082a2fec1a393c517ea1a841f983b3180604d43428b2caa9b1dfcaa6551d9872290c636cc6d2a3a3172aa6cc49222a4d8c03880752741552eaa383db0991552634f943f8b42166c297857b287e186aaa3c531068d54be09c92ae8eff31243bf952b871a4d8aa8dcbb5180205e45c554d58a3603743cec14703611dfe6248c050efe0e161c2952a8eff1dfc3ce8b23a2ca4d8a3cec51926c6018ca8d94d501de2f623bfc5a70b42027c20a863d0c8614c40859363068e48ec038807506de45941d9849127421404a978c5318ba02fc1f984270efe1e74632812908f231ac24f84dd16452cbe06a81b0965b14bc5978b2d0aba1584214554581d2122c9b155438c7a190c02180470921550614c8820a51701049454ac593be2b141a88ab4a6e314bc9b8553b8b3654ea9b5d36b21c154fe1ea86ecaa7b0064975553b8c6e1af2a6dc52f0a62536aa9ac0cf036154ce24f94bf094553562998531005e535289dc20104aa44eaa90c257243d54460568019022d4d6603e91d283c316842cd81e126b2548430b5359a6b2166c81d94b526eb0814a8853598c7a18dca96953a984b157c9ba4c09838616842d495332a6e0bec9ac82ff04ce302461292f3045e2e529acc9dd0a5e277c2cd903b26b227825d2d535030606145d2553baa661a72a9cc041008a09aa5e7c299179d54de29785330402078a5f8cbf117e954d65e5818f175154ce297853326af08140f14bf1a6ae2fc2a98c6530b721b72a97c5310c6e48d41a347a3aa5e2fea1c0c7a307060e0462a47a38f4631829aec53126b954be5f8854118054d969b28c6caa5b14bc299933aaa5714bc298836909ee0d9aa94d529168213745bd552989ae13445ab4c4788f24b2a605cc470a6a302a9b2cc1f0a82314a613c8a3126a074c41b4c0f98da312429a8c0e9793195c5e44b15984e30b21fdc3fb13cd2bd6108863d0a5e18dc909915926c9299e5338af5162a022c555552785ba0b8c56e53b3a76643828d5d1ab2a4b05ac0ac8bb2aa470844a88543f841e463a89ac5a10b3644d29b2c5a10b36186a5e4c5b9287d2f1e9b28bc6974f2f245d3818917b546ae8d58bb4982b0e5c8c741e18a5e14cc13d827903c1301e31e86370d3d2fe6603853518292fbe5fc8bee984f2edc2338c26aa43081489d551f8a5e473e03891ceaa3b17f4619551b8b4e166c298838d2a330f9c1a351c583f247129c8c0ef2721545e1cb857eaa2b4ec4a89c39308a15436a868a2aaa230e548c7550f8b3e169430b550d87462d02a85d50b1dc6059c669550b82ba05cc65e5507aa0e38540b98c9aaa0f05bca835133872644caa84cf3f19a608bc7ad550782f2334a81cce47208a119c81c55059f2241c4284906caa071a5c241550197422f1c0b58c04a9ef53dc6974e19806200bc0198e1919b605ac79f54ff9ed205cc68254fd8a0e141483554fb8afa1ef43f954f98aee15e403c54f79f2205ac0ac8e5d02063cc2a7ac7f313bd53ce02f80630965462e2f3804700820e948c554f19a523cac0af8e56a9df202c8b69166a9db17ac33c8660a3eb19648fa54eb87e635721ffc5e70b3a0ffc30a54e98ada5172162c0730589539e12289dea9cb09444044dc985fa37229eac04727a9538e17d82fd12dd538680b8d0d02ee391a48ac2dd012a245492654198f2250641264f1d85063c72926c2dd2499537e09d92aea03f407c71d8467205949e6056921f24f153768e18324a9b70e1c1b4512186064482a04c66922511ff60888738896b19b425a43c78cde1ff215cc21b05710efe1e3858b077d463e2978580a1a343448c79182a64b0bbc99246f1a3c20ea4272909e8aaf14ac35582190de10cce2ac855706665022a6cc211055d088e142822305b13d7667881591eb9535e75881891b6912d62ec84b4a9ab01fc012501d9c7211a480e50899b0e0654744471f89a2422211ac71f0469430e29590c2a7df178405293eea9a736bc75481891ec129a627d84f914d145ee2f2917aa9a3069c7c646dd85c2135c36e45398f6a14e2a63c111298d533e2f18f96a18b14ac862451389a2144aa66c3a90b8e186c1f280818102474aa65c217029e0b7415c54c989c20ea4a5783e908824742a57c3a9295d5316a62908ea98f) (ReplayFast.packedGroup 6 0x246c2e0800d00d220fc434884f043e17a417f827904c6078c60490ed108a136419e90d1298a08ac2ad92a31091025e44c885b0faa003c8d487ff0f0e20043da865f0b821934356802f006a18c41458097247a21a42ee884921261994984884488bf226442d87d5001e46a43ff87b30d52197c295864d0d5a48443458f0108be1f94140865b10c60cec427445f806200d4230845f1c9d22663ea85c111320b8c00787d511da1954a0347d58faa21ca456c66b21291f563ea802f006a22b445e85c9075213941f448ad90da22b442688b318622112459c067006601ac25d94bf1f6221340078067005e01ac25d94bf24e221a413c8d2d045e3ffa456c2e5001e20fc48d8838914f1724272802f006a0ea41f447d590e6216c4368839109a022c19e800f005e00d4034806b107e0bfc17292090c761c3c2c28869114e17443ea8d1904624082454c26721f6066a453c85b0ace21a2452ce0f199e057c76f48938b661ad2446ced7136a3a02007c00f21ae21e20edc5b303b51a867bc94571c210c160a78914801f0c1400786a09113323c70281591bdd21f60988e2e801f0c14007800b00120552007c305001e229c27788e300ce01ac25d888905da21f48ef88de90fb019c0058117111223b424d811106063ad2007c00f10fa13bc515487d801e019c03583a309e612dc43e808b111921f6033800b023600c4017887d1152125c0888de3194a057c738488d806200bc446849711073cbc91c8e5a801f019c007806b0a0212ec45984fb11aa11d41b288a50116220c456922f112522b624e88f8914b01ac007847506ca12744528303210a22b447cc35120c5235646a91df1151235604584f9111922ce44c806700ca002c007806900d60c0c86790850cf6436c49783690236240c24a84fb11aa0d447ec8ebd053240f2450c35122210c1643c80690be60c1410f800d114209ac84281e29143019400484fb015d1a8645088f9127e022c459449f8cae47b21c2c0d12931024e037807326d5014602880930dda02dc134d0e10b424eb2049c26900a202dc1c28093093e0e0419c859b1b0252bc83b4385816e0e0419c85a70c86166c1f092c70991024e134805124420e0419c859b295e09a405b81b1012654dc0288269016e16842d4859b00ea01cc0a3935906260e14135861504fd024e35080510c8619140498053098203e2350c26925d603a405b85a7027e190ca5581b0893f0c6c049d387175602fc6154053805e14cc298928a80a32e840618051093e014c57c94db0d4230a45e680c3185a11e403e8bf3016e2e1c06180b9175602dc1c08339176e2c540af809317ba1d841f691f08d43014c24f8af929b601f41c083390a5e2e8c350953706362f2c5ff8c030f462fec23c8b6326e62fba350c053093e01f45c695370c7a2e8c31b86a115f2536c9c48c390a5e2a4454a8a83176630d25c6d53717e22e345ec8293183d2e36a9b8313179d2be631e8643171a1242029c0531741127e02880b70f3a09a603e8c0480a32e84028851b00a7031462e40519742031431e864300a21244278826918b901465d0807d171e2e54029849f00a2147c5e5449f8a3e2ffa029c3810672169c2cd83e90a4a3012028c501018602e403e805100a60e04297851f17522fcc5fd8ba322760cac23c87a306ae2be45b1875f067a1e6424f4b95971e2e84062807d07020ce42d3859b07ca2ff45e88c4b18aa11e428c8c550702315c1dd846315cd2e3e5d080b9018a14bc29894db06da10445d64b8d870e4da25c3c13f03612e0e09f93a080fb030405d807d27022e0c5c68b8727da060c5c44b8d818201f45cd938117462e7c05d8b8322762e3c5dc8b970a822e34020939117292e361c0852f0066247c29a8b8c972b030403e8b9b01762e0c9c08b89030e2e5412b93fc80fb4f8405d807d17612ee6202826880fb4fb403e4bb387020ce4605854117f101f603e85a70c864e0c26442698a5e14c41344ba3872a55321a9c32b06a52e6e0638c3297230dcc8c04381989248ec6248531278a0e021c2c63d0c6e55221c0c381070a2e420f8c533185e444c0f8477f81a254821c2c3850a66444ca968c2e870b54b40f8438197221dfc1c083850282040c5f3818321822f4a1c2c38118922f0c2988bc1068e0f6ca958b9a87030e046248531070a0d1c6248bc326ba1dfc28483db2a562e621c2c77f070214245c88c4917864d74298937926fe05045f2815917310e0662485312a8e31245e1935d0efe2f145e18c4926ba0e045c88bb9070a305c5ef877f02660a849c68f7d17d62e8402c878302b22e8c5de90ef17c52e8e9ae8ba30282040c5f64ba387da2efc5d9842d07e617f45d191f3176d3df67be8c48a71b2f0c62485312a564dfc5d04c1797be1dfc09982a118924d742989363068e01d41ed938117d601643c18427173205640b58be497d700ac013951897bf54b460b4bc5816e4e349c0807d27810e161c28c4897732ee45e28b9e977331247be8bc2972331245e1853117722e449bf8b9e972331245e18bb90c7a18dc350877f26ba14c41a383db17362e645c886850a1213845154bb997722f163bf8c4902d605645e2954517d52ee63bf8c49271e05ac0ac8bb92a8a2f7a9c7d38f0efe18f431b86a118922f0ca95955517824d8c03a810302b22f9aaaacc490d0a28ac29884e1068d)) (q (ReplayFast.packedGroup 6 0x43e32c86c4821b3b2c6ea81891f21028e765818f1ba902860c28d5c806f218c27b891d006e251426b891d10c6229c2fa81a70bda017c02e80450362309c7a64037808e010443188a70b46226401b88c907c217b42f380a1251e242c49a893d123a017c03080631282422c25c8563093641ba050c0a1114e168c020804710c6226401b88c907c217b449a85e7127a247402f805d00c2018c28185070146250484584b90ac606c47c540a3808e01044318899251d028645385a30082011c4318899006e23241f085e70bda4a3c4858935127a247402f806100c6250484584b90ac6126c834403790c6229c2f689350bce24f42fa88371032247421084f7121613540238045006e01040218ec31fba41746e6810d021e07440e6834d069e028c05048a78082011c8e38862913316642ce841490f317a4a5a82790b3e46ca431c863123a236c43c894500be01740d881a709ae226243cc86311b6247443c893d083a229c45e84d5119121e6431805d002217144598879119122ce43188db11a62472439c4cd067a414a431c8b3008e21cc481886311be0fcc7c048df8082363244cc0411131218e43188b310e6107446f88bd0752240c476801700c6141c0c5915d101645b447c85c724b523e649d9249124d23b6476850711f1240e02f805d036123e602380410086352c1f98e8491db011c020804329d63afa46fc8df10c622cc02f805d008206c40d388b709a2226644c8d8891c706340ca8e8690e7238c02f805d008606c44398ec491c701046e748df90c622cc469c01700c60ecc1a18419114e0ecc9be8d2907764152467c6350c721242453c041114d22ce431801700c6234c45988d9117a0d0c46748d58082010c7618dcd0312143a467c8b500be01740d8937d034e13546688f85076e3de245ec01700c60ea445dc5c924b522cea77929f1109229e6e68899808e41b41f9906490f34384a2f487383123e1a431c8cf10c62392434c6770921218e00b806310c60d14434486d80ba0044870486980ba00449eb4863802e018c1a188bb00be0174030890d067a136c023804120a6370c1f9904e8fc71f8c21783a50bce14c4297838127860ce420a92f32125216e209840d0b5921562449264909f04ec08b811d091e4bd2426c84d1a4a0dd468e484d86e60dfc68f4849a1ca104c59940338b8e0e84748852f233e4c8c019824f21ee4caa2b8c5712205211600490c8907f100405980af08a2112c04385e91add20e600492ba86830cac1b883409037009c05c86da8f7b1aec8dd47ad8a861ef41fb46df933648a21f7c64d07dd1ab6004913725f11a2e331849b1d0518961cd85d307ed11ce120823f1fa111b66d58d9f047a36f2106ce3f02d63412035c42108362aba034cd13286a3fca033c4730c4a11b2032c00900f20834107869c80b70024021918c806b08643d6909c8067171c2f1843d0ade1852018d221286a0c8a017c21705ba511c66a909c801f375c82682431fc900362d583e4801706340ca8e7a80131ab401a887909f600240078065015a21540058869103601ac2288f271091002e0348067006a21e401782af10da20e4007800d03be206c0058031107e0c048428d4110c6046c0e9885b00d201ac2af85811d363e541488fd28063022c426402f806a21e441c85e5005e21cc986805b10b620fc2e38653108a13bc36f84d310a900be0328031109e4c6c007806904fe206c3458031005e00cc241cfed19da08cc7cf436382d6055c656403186c61ab40078065006200bc0058009001a01a492c884f09060c2c18680ad02aa077c40d8855107e069c0a78d8f1da208fc767448386c619cc32c92590d5a019c005800d00d201ac8d790850dae15fc2d0869b0512120c259484f86c6496441f886d109a022c41c47d58b8a47da356c4ef06c700d443c422b8b8a179430b4035845600d41b1868b84e221a21b1c0350faa0194007806904fe00bc0198f9f19da08cc3568fec8493057c77c422987723fca01ac22910e600d4017824906c608bc68282e50456177c345883e86c700d4124822b00663e94172883f1c320bcc1868fac849300bc01991cc806b00d416d87d5263608ac10b85df001e003442d886d109a20e48a682f9101e43fc4378249281602944318b711092178c1b1884e8fab08a44394035845221cc0338031006a01ac356931b1c7e408c42d884d067a119c422902f186212ea356c2e5114e211411582170bbe20fca2382f30c5a1c721d0c5e329d108a64268839045208ae007881a84530e848a640978b3e0f92007c22b109a1374115884d0caa003c04b85d110720bec925409784561ab404b886900b6171c13c8035109a08ac32a802f10b62114171833d0fe2528404a822919cd1a2e6218838845721cc42d822b109a0b9404b86590d7e1724422833d005e00d4a35422b845620fa332c80f0f8a411a115c8390cca08ac43980970cb21c3c434422b8cca003c177809705b64fdc85388130d1624a4491822b228a247a345c2db001e4fdc3a687b510e62134453868b0ab62d74434468ba11e211233fc42120a9199600793251596003a230c5b10c01117e2e2928e8517170c33f41cb83963a42137c15902ae326a115c56d16b9025e4268839012e0b8c3ea40978faa2264326800f0cbe216c29586a923521ffc22f80970fca115440087b504de) (ReplayFast.packedGroup 6 0x43647df8f991e8a3f4c66f8fcd03fa0304098853506fa22ac2b54871869219648f0845f09c6171481d88530d024c6c38584cb000617dc30e86170bce21c4225806f00da02dc06980dd03ca0424443830923364f4c35148879f323d147e98fcd1c3e365c0fb853506fa04ac01c856a90e301d403b83930212079435183091f9e3f342338e1e869319648f0931b28d20d24351838d062a1872435c94903a626ea433d31b05ca275a430c2fd12ed216617e894890a7214c17a931b05ca26ec17d885385d246bc98d82e513ce0ba48d782ed13a1212e17a908c8f0306bc0d6878115f212b4293861e8f0306bc0d6893f15f211149944687888e111442286a30c260c922a1c06f03bd11de33191230f664a742a184770d0d1c96392831e8a470cf48f5918287871b04361863b0f01029e17283c2809f013c42982e5109649645238a3926361c3ca54833d149618ec27194bf0746069c1d99243012a029ca34834922ca333a053cd150a463322027c85305ca212c92c804f09b628bc51c84e309d6029c5458a22809f212c42984cd084214042fb83b324b228e404a833d0cae0efc3b5875d0f0e42fc02794851496290451186590cea13dc84d844920a9214e92c8a18909749644fd884385ca0a5241ed439101d20ce2e48d050dda40aa414c07524a5209683f9298900b1984498433187220cc41a243fb87f60bbc17c89488fcf009c06191808eab033c3aa47b782520dd423c95328f1b14b41a890a88f170bcc59a476f843e0bfc1334405870e10146d8476384ee2114392c65923361a7c1a683208e174c6c2e2870a8e430b944f0470b8cea15b48cf8315233517061728c308b23179c2e286148a7b171430d4453872a114a29dc27128650e9e1d383368303026c8fe809c80cf0c048d740038006019c16d88710b82214c0c0870b100a1adc32a884a8303009c0148b6280cf0b6c1729317109620f4013802b005a00a44218853217a08643c3823700ce1c94384876f030214241df44719f6a3ebc2a08f9a885719cc34f43d3994e34b423c8d22878b01fc0aa404f8cae4bea026c7f307a644c2025c1112292431a024c0d704fd000e42c853b10c214f439085bb168e1edc3b7878b0f5e1e343298501004e00b43f383c5077e2d742c8884b0092012c027804d005a00a49b78471094618ac3cf8763000610ac2ae85428fcf136427588dc8e43194c2dd8b470f6e1e2c390888710c213bc32985bb168e1edc3c587210f5e41fc3f388f68e4300b401484d92a9514f6390889d0a7a195c478453d8b7600b4015853d0f5e41fc27789430fcf175c863453b90c21c8443587e7118e1c8441287cf1272435c4a186670b6214ec3d7907f0bae44a417d889c904b20cc277894309d6241417e84ed11ae23540e9889c8fcf219c41285b90ca62d1c3db878b0f5e41fc430802d005213ac27787e709ba552a3f3c8290fce242243bc2ad055624a45418528904b16e45a387af20fe218441284ef0fce23da433c8610b722d1c3d790d710ee41fc887472190d6129432c84e309de117c94786c10b5e0b6c172884310ee175c354852d005620f410c82370e421c743ae91390736234429d886691a313b4468453b805600b42ae853a96c7069c0c04b5d804e00b4a224b47805600b4329853c962b1394a544009801244ca57ac00915e92be600494f8959700249ea461f8012187a557c00927710d860048360839f00240e74a8380123cd253ac00922dd26d600490d4933700248bc478580121e1249fc009264d24f600493489277002498c493780124c7249ac009262124be00491ee9253002490a454980121522047c009011d248e0049196923f0024892491380124562488c00922b51fde00487f68dc30024370490f801241e2486c0092239242e004910091f3002488240258012009203cc00900f123b60949392845323b41148ffb076e3fd2114c3bb045123b66758ce9076a339a475cd05045e3e9246fc65322bd235625a83d323c508160f2925f040a1a8a469c6430c7e18e499e48c380120e4c88348bda38206540c68e8e916f04a423c83f32aa122ce1768f1c915f1694a6642b9807e0ae2453c03f27b521b62c694a690c70e8c53a4007807a001a312c41b0c4920be09c81b0905b04e49d043338b460cca2a2c64d0a890f1e17583c686a70dc41a9438584aa0e121a5c6790695206632b94108c67195c31941b3811a43c2003c1b3000d1c7e2cf92248c4f11d496944b985ba2d1a22cc6a9206d00060948000869f00b4913434d80120e5c107915a857303245c841d183a20a5415c4207840e0c7a15cc9d3012a00c468841d1a0364ce40e38fad282e08b47f892e52155073651583a315764fcc59f91dd1329043e0049137222900de020804710c6226401b81cd075a10549f585e70bda0744489882f120228ec17e8459101a202c3c3873b0f6642448b6834d1276043c16d82b905ca22ba15cc14f0571043e08788eb126e528c493434d85fa135c1a686272522272a1a6d1e911860f8419c948511d507464318037008e01041d684150bda4fac0e8882d12221f9c407886f121e500444741d183a200dc0e6834f221e20443d5834d11721c7c45b434f806e218c0238041039a0eb420a85ed11fe4a6440887ab03a223041a6c42109aa23520e8c863008e01041d6889910da0f9a0e6c4f710c5))) (q (q (ReplayFast.packedGroup 6 0xba432c91d9006246ec8158d0520460edc145456b8cb21afc2cc82e9281a1ac4136839d23b20ac42d780070566055478f8dfb1e5e119c2b545d787220e5c158828901ea15ac946820d056614860b88cbc88e33e941598ee6873b1ac417486590d7e167c2ce8741073a11c499c82d10c82191c14387630bae0e2c1c883370a41175e99c869b22fa148699b802488e31ac4174874104ee196435f839d040e476401880070f960c6c422847108a60e342908fa519b605c479f45218a42346c698853513b9148632c91d90466408c8198535012a2a8a238c6b10f960c6c174865923b200c43df86b105d21d0413b86590d7e0e743e5884506360ab413a826d040e47642cc940d0b361b0400386d10cce148434894691596155444c84c113be09547eb8471252e175c29a8ac91546108456945d79f263ccc0c18ecc8a43001c32c86bf0b320ba4a0686b104da1f2c3a08277073a2114333869b13ce197433a89df13ba175c17486b104da196435f8599281a16bc00386c9101e1f542ae85208ccf196435f85af0ab615cc4f389df0bae199c364880f0fab1f1430089e08f971ac4174874104ea196435f839d000e0c8439286750f961a8c8b290fc8f97459448847418cb21afc2cc82e9281a1d0438b47bf9a5240ac0b88f868e830e64027471787f626ea371c0710dc51c2e99992e70dc701dc13f46b18cb21b0426082e90cb21afc2cf82d50d611b460358ab3159901ae0358aa1083a2a72358c6590d7e0ba418f82ad06461664a0686c10a3206c40678d9301c518c677c8f2b0b7b17f4799420785d2072415582068b232a241778b748ad7270450c82ef157a1744177866b15762a7c8bb8421107914864e582fb05da013c56c4459951e0bb4568439d8b3e1664a9c439985f60bf44a342b5805a00ac0138cd885370a6c5688a8f05d626c214dc29b12f60be4528429b85e60bbc4b4428b8cb247644f740e381c60bdc17882fd14ad038e07182ed128d038e4c282fb12c100be0d0850c802b19ac14d40078cb21c2c98d8853002a0e74017800701c60b6c4f989bd13f61efc9fb40e38ce646bc184869e800f00bc003801510a6117c265931b05b61c2c32c80e306121a8c34f855b0cba19cc15a83991392175c145912887330b6c9fb874d214e1ed4409908f228a284a071c015043200bc003885308be132c98d82db0e1646bc07186a3056a0e644e493f70e9a206450943998ab60b6c1cc42b58432274414182b50e9a206450c40e3a35e001c2dd87d50a560054429931b05b6171438582a1062a116407185212076185c2f3856b13a20f1c4af456b843215ac96189be8ad7086435583c727ee2534a31874c81c70b6c4e28a2f10ae4fdc2eb80e30e9a52f4500445984321aac16d88651392290407193f7140a11643a645218ab64c6c8d78007002a214c16d8399097227421ccd1450517203c40587b52122423c9fb89c081c70e6418a8433108900be29080070ab61c2c429802f002a0a2c07144598b7a14ac1cd845928aa431452090d712ad038e00a8219073a214c38589f30ad6429c40980e3228a27ea2b5c39d2636005442982db056a0a0c4de428b8432124c22f84cb26360b6c14589fd1032127c3a68f528517132c1cd856b1426423c982828a8ad70e6c2de82190d56514c3d78767211e1b8c6204521873a1484003827b03924c6ca1a830b0632214ca3489910c623eb2290c70b2636171422f8853000e0e742c8919b0cee187429090bb0ad51646a3489910d02132c00185f70556052418b8309062a072481d861d24be1bb4290856b016e034c44385910c631ac43188f730a6a3daa358ce490a6a3902318c6310a6a05ac683463182d6343a2c8c03d1f563cec70b8f9d1f4e36441be81fb025608fc39b402f8bce1714318861704f6164421c83990da218c498d85e70b8a185c185831904da40ec1ce948f1322001c42986b1002a2704017894e8d630cf4a348d071c8205ac7b546318b8a0e642498007002a214c22f84cb26360b6c2ad85790d62105c21c86d10b761d0432b908f067a127c3d793070c621c5a3a0c0150e820a0c4e04741802a214c98d82db0e16284c10c80e3056a1efc50c4717a166165415a46d1873a001c295801526360b6c423821900f212ac4f589ed01c6195c22a89fb115a26f2358c5c526360e742f3948f1322214c30d831906161d221cfc01d0046089a1cec4e508bd0d260108023051103f603b80730965001e0038a3901c7117c271865923c24c6c33991af0bca13e427d830906161a7c952853c800f28443858a3126360b6c00a86590b8a4784003874d27ee271a003c9f10b86025442f85d70a5a086435586810e4621bca5e87cb046e511c501839d073e09b40f985e7073210cc30b948f108a2be42ad81210da24e64003871701c603f43a081070552323200ad31b05ca277400a855b10ce4c6c172870b13be214c22f86b113ce0d2427289d28d634c6c17280150ab6219c38589df08be196486b8673235e17944dd894906120c2c122869f0a7a1f042498515082e1eac28989da8693423c35887ae802b171481d931b05ca1c2c4ef801510d60d222b5c61d0c2e179c57e401588be138c00a81c900ee01bc03982ab127e12cc33b919a8693171432c88670692478481d88530d024c6c385845f0996000c17285f710e250d418a83190616) (ReplayFast.packedGroup 6 0xa2c06983651b2615d218ec0310612196435e8599281a17241728705063a174c32e86a993a61aa44fd474180620b9450c8a9f05de296a32ec5d30cb200c418486bd0b3250349aa82e50cba1c9650c870b886e275a32ec4db2905174e32c803106121af42e49355062e174c32e8e4d0e0f1bb42948a0e8cbb136c81c45d38cb21af42e4803126aa0c5c18489ef0a521bb4726431d8e0a00c418485d3063a1344825431d80620c2432c86bd0b32503415581c90b920b9416d8007143227ac50a89d7063a28422e9c0310612196435e8599281a172417282db000e174c32e8a19153e296c3a88aee8cbb134438293552905174e15586590d3619d435e859900620c5418485d30b9208746c084d52981174e01886590d7a17249aa83170cba116426a941b0dda3e442e990708cbb00c418486590d7a1664a0685c905ca197222cc0310612196435e8599281a172418b82ad05ca53dc26884d51432116454f47058062196435e85c905ca14441a346f78216201c0c181891ae91b2e6c28f49047e3d5235fc0071c62252c13889f48d630a0c4e846a985de26f229ad0411f5214d481a467f85260002333c5091e5519764fd89d305e6252a316c15f02b2381a2fcc0d100f1175e70a8dfb030637922e9c5090b233cac2b5c1571cad143e7b0900d0a12402a21bc2ef13810c762e887eb26021f4c10c862c80d30c74034803105ca10dc04a85c3000e2af42758abb09aa069c210850f0f521db485684f7155910de18e80950b8601a401882e505b6053c2b584d5099a41ec17a87070e0a1db485990ad086e28622b5c06909d6283a266c4d5029e069c48a44c3819e034419244718bda105222cc2f312c906f60de82270863006414444198ea2270218ec069262e27aa034c03105ca0b6c98b8459063a274c20c89e9086227ec86b8069129510c6003931700620c744fa82e513a60b6c1ce441980624c5c18e800713ea0b944e982db09fa10c218ec459262e19dc01880070cb2426c18e84f7067a1404224867f0a02112419e83810e42281c04a86ab043210648618d1310e6173404d86bb22fd0c7622c84cd262e00c417282db000e28cc4ee831d09fa28e43a889c6863b08643558a330842170c280844914060c742e9839b0ece316c89c445980620b9422c84eb13b51166275931713de136c22c85b704321aac0038a250a560cf427b89ef1402524c2e990b888b3001c5144437a1ae13f44ea94cb12990ac69aa869e80d3069c88f4031806219648ec800700d2274c4fa82dd056210c64fd839d8ba2310c4de42b18cb2476436084e313de435c4a584fb137a1fb44f44281a04651b48154069850200c41ce86590d82138c35f91d9000e0254218806905ba0ac2034c9e713b6275c86b867308420cf44a4909b09f609c422480688863025427185af099610dc4ed89d708420cf41df883308621dac116875d230510de16e80950563053ca0e4281800e196436084e3145200c44f081d18972272a018c39d0cb21b0427180310d7e001c02786a9050209b421b82b103a228a44ac89cb142a177c10b866b0cae0cf489490c3101a281c3c3948709ee28720e8c6590d7e1b04271828104da0ac413881d112a50ac617f8459063d07461408271086e013c158839d0cb200c435f842103a20bfc04a8833045a253c8c186cb245110de14082b10cb200c48ec800713ea09c44a582ff03a10a0602782b1073a196436084e300621afc2d791d9000e0a044f789bd13ea48a40e8880f05fe21bc3e2894b0a7650040d3855b13e61ee433a919a8503013c1ce86590d8200c435f85af000e0a042388a15086e2702238c09509960cf42c784318ba210843ee83be8503013c1ce852b0cb21b0427180310d7e167c00389c5188228a433586570ba20a043e687668503174435484cb063a280426084f722520b5c50d880d050247521cec6590d82138c01886bf0b5e4764003839d009e10c44f88a251466271c21bc4210ba219ac3029117225510c61ce86590d82138c35f800704da10dc22c8431146511662cf859905fe45ac8d983231b264f740549165108910de136839d0cb21b04003831f05fe163c218c27112a90e760038a330cb2476435f843113e2277416e839c8863196436084e323b227c42108a24806b27c44ee8a3905ba025486b8955138e09c401a439d812a20ca1aac1c90c420aac351428b886e10c403c42338cae28e2103c2f508b100c632c86c109c60e7416e82330d62081c174865923b200c40038fa51a0a40cc01581f705164b9c224870b07260e1c1c6836f07da08e4351902f204e408c18d803f1ed2030409992d500b21bdc3b2807b06aa36d412a8fca851708cc81982e90cb247640188d05040e3e941ce86b10d7e1664a068007205611c481194690d360a2c33a8a290b2215742fc8b6f18862a1a238c3b70a6a2c2c1778a5e8517196435f86c10d460c6c3de4233873a0ac435886590d7e1664174940d23b2001c107823325ce15fc33a86610ec6244c39292cd05ba46ec14d423385d208cc3479165064108ce17486b107220e541cb8063073a196435f859b0d821c9418d828b0ad6191c26182b3040e0ba432c91d9006211c41198cbc8ad70e5c1ca83910d62018c174872506360a2c32c86bf0b3601d40848007073a09b48ec80310b3250342d786490bae006c00f856a8517)) (q (ReplayFast.packedGroup 6 0x31d238ed1a90ca64afa383cf2b1f0e060c76247059a6a379c0c48dd88e0302f46c243d187a24fea379c1891cdd1bbe01c8d568d8f02f40618c708227039408946bf807623b2358cecd0312375a354c189031a3782348c18b1abd1a1e0c4818d1d7119861b786ee8cbb062c69f4657847a090469c4651891a047a319c5c724a1174e2cd85a707c916f601e80391af1165601f803d1e8d15d67e281ed1fd114d60fa82a8840308040ef42a38e020a8a025c669009512e622781710fb5127e5218421083a2b8a241c67d092111666bf8ed5031e39fa229c16102ca3212227d19d111111167358ed7031235aa21bc4370326061c0c88d4a886f22340c281831aa5097612e9246886331d469d815f1acd106620c83b71a5e0ed468d43b7876e0ee482c4419a0aa34a41dd906c87fb32041f98d22878f351c1f98e52873b07d40fc8f9e8693120c8e688ea84930924676412f83a60d44097428b8fae451a11bcf9102fa334a119cf9102c638520e0c687088a111c3fb884504f60c920ccc14501ba20e2097c0a50bc21e44a0c873d0b2a0ff2004c041001101a60978133026a380a01ac5a70b421052018ccc9045e3cf200ac1470965001e32c800700620b94034819921ae19cc00a869f23364874119828b06160c340e089910d8e4784277909b217612cc04e93430bd608dc35e86bf0b5e1fec01a8a328517513427784fb06ca12cc9a2934301ee17ac9028f96846b14ac22a926a83a3359c76881891cc907060e08199002a19cc90e919b0cb21a7c86b806900620b940038235046d07060cc84ef0cb2066433986bd0b92070400a869f233601a400390bb13d602742298a0f09aa074421080951a4d08de33986590d7614542599345097a12fc0dec649037a16b211ac1990daa08ce00a81990ce6487432c869f21ae01a4003940d0b324a3c28a90bb096601cc0a3943c838300c417289d700620b9403489d908aa00540cc86732336156c32c869f092627740e0828a8393124c2ad849e8333196411b9235033200c416d82e500d208d411985d1039226f462189d2839300c417280690392270c1a489d8839300c4172839d012a26ec11a84db03320b6c03482330ba227743f8872d03910e7611a819900620b6c1728069046617443e34349846a066401882db05ca01a43a88232846f066401882db05ca01a411a82330ba208dc26d8349073a1f1c50d439d88420e743a889c2873b12542279298869327644ed82ef892a4c3c94c42378cb20a2c32c91e1073908ce32c89e713a21ac421b8659144619c422a8233097228ba119c6ab246a19444fd8095147208cc29587f10de6072211ac199143200c417289d705b610620ccc199000e272a0e0c4db093d066601880070e4200c4003806905b628545238a1d043211549508a330a5622b200ac06900620b6c003865905420c240cc84cb046a1aac21883c713960a0c1a48a47143a0bbc335821927ee11543a6874b214e1c8c39d881309c6478400a8a2913ea125411b86330f1645140e043c7a1ae42144e58a3b078e2562218c349046a1aac0188315061201a416d8659043210c486b940d210a17c422c89c3139226fc3c691e1137911662f8908504321dc43a5824708b2255c4a689510a471154338928088b309c41758ff088630d24018819900d20b6c218865913a2270c4e3865708aa132c27191e1138a26f494c8495012a148c83f81c8886308d41a486ab006201a416d8283086208cc5118a3908aa19c429587e50e96464a21bd1e113f510c611a803105b61d421a4c2350332196427191e113d6283c25c89c0863b37c476b816b196508d601882e513ae00c49aa8317062a0c2403482e505b6001c18e90d7281a421492f85f113be27644f0894913aa21ac2db821704e212d47a08e1b0f7605ac11a431d80620664265806905ca001c18e89e713b2278441287a509c6276c21090a4863b00c41728659051747844e941c9867a1ebc38e8767211e0efc43685fd283d06660e480310612196435e8599281a172417286a90516196435e85c903324e9401882e5063a275c8fc89dc863b0a2c32c86bd0b9206649d2803106121664a06831d143247e451c431d8516072432c86bd0b9206649d282ef086e47e44e3428b839200c418486590d7a1664a0682e50516136c392428b8062196435e85c905ca274c32c86bd0b9200c41848599281a07243a082f50ca10726155803103924d5432c86bd0b9206649d28309062e0c540038e4d1b02506c376927f1b2606ec145834909b6135438386990a6a0c7450a43498062196435e85c906120c5418b93551c9a36046c9941b0d7d0c762de815d21cd0a2e145898b04e22c1a145c4db142106ee7b88e4702ae3c5a0ccc0310cb21af4172859b03761a442ce86490512174c0cc4289803610c20ddc0310612196435e85c90b3a4d5418b81bb1c9a506c26441bb800e01a415582ad00620c2418a83170cb21af418e859b0d1e19241728349051617242cc940d0b3e0a242ba91cf013a116413181bb26ad15d6003803105ca01a415582ad06120c5418b86590d7a1664a06831d0d1e166c3248349051617242ce85730cc2211432e857506ca13249cd84032836038232ecd93015213fa144c6590d7a166c324859f0b3a166414d826303760a242e9c0f709910a2e34785990a520e5490986611072) (q (ReplayFast.packedGroup 6 0x55c64648139e6239740af8d2e900f201c6f988991db9201e403889902b2324a403c8131c1901ae0359335100d280ea6b8f688d631ac47c9406b89de01ac25849f3aa0e41d2035c4ef00d527c646386b10f2217f44e449ef82ea38fa4eec17b1ed101ae03585f7217613eca8949d585263b024e0d4d5064901ae403806b21764742035c807098201ac1cb8015137b541ca3b4825850a0092035c8070982209418090bb00d627544034825a17653cc03587a70ce6201c36b84c1138250a41c788450e5b4b94192406b8ce6201c260806b137a0fac180882480d7435c27d880725ae42ec90f84c1098a1e9c249946913ba0c044f7864b00d60c2c40c406b918e21c4035872c93df19cc34e830f18da03dc4f7864893bb435c27d880725ae1e9c4ee49ef8602481a4eed2030eb904be17b812e93ab01fc40d8825a89a462211ac07f058e0552035c06b08322094283823515ed27263968f86938342ec96349bd8dae130496e496594ca29cc53d8a930f122a124abca6b014a25a249fcf611d1e0a4c7a745f3a10a17ca119c93f046639740ae8dfa900f13bc40349558372077a4a8c15702da3c32403c7a70962499486b90bb09f602cc46b436386c637fa239c8c70c6211cc0ab8806811f18dc3228643011d24265d28ba68d8f31ac602815d17d9031e06386c6917b08cc45e8908927f08cc0ab816f1e6108ce1198ee28baf175c49f91a2929f05e40bd8cb09297057c0b08d04928737e40bb8cba927f175c0ab893982d632f2391cecd1d4617f476247018e461c02494c2990526401a48acebb1d3a0a3c7544873851e0a9a379c873122a061437949159ae2060c6ac49139b9e3cac0c78ec48147028c798491184ae43923dccccd02fa3d92105c20b0f71215e42b82371ed12426818815b1e61214e42b88531ecd019606b8064920b231c31881830e0e1e342fe8ecc91ef23b47718e8f03223dd2478cced1a6217f469448ed91da3c6c0c58e7691db061c91848dd91ba389a475c40d29c9237672f85fd1cad211e0c28dc08fcb18c43f28847030e17f4821423594ba08d45744871a0da40042fe90748f5f345c3d7818503063552105c20b10e2383246bc74111ae2372471c5f70a5e545c63646f7800e13a2105c6f70f7106de10581b691bb35dc0c48e7691af06140c18d6083a3074446ac8d5030a060c6a648d59af6063c73d4453aa0e114a439ce871b0a063c76e48079c4e17f472f478d8f1a3be23dccf291caa055c7c246f782de05746f945918b223e1a2b5c8d51eb502863dc86f70142201a229c4531f2111ce318856b118d11b6239846d10e63fba46ace2702ae3be2468ce551a4e057c79448c7a1ce3d6a45ec16f02ea05746f748ad9d1606546c44847908e3c640c18eb891573db474381911db900362cf800c911b48ec444485f84ce364c006485790ae217c68081591e11215e0ad817510ad21ae0ba817319f91fbe3f7888d02e605bc645436390d60d8c0ac8c8a913b3c2c71e815f1a0522660ab816b19691fee3fd8d44911b33ac0b58e249113166c2d383e0910f166c2d383e88dc30894012409785a61b8404b82d490fb3e1481481711a4d21ce1218fb890e3058c76e46ef80761bba436c06300be12da3f0c07100da12da3dcc6f71ce512e63dc8f8488a71f846fb8159192d113e25c844f08a632a46f3486b86c637aa433ccaf02d637b2432d1ab171654945c281571711217e0b9815d1961215e0b88cb890a733440b28ee0908f061c0c58e7488e711cc236483da6c200d241ccc9302e639523f7cf590fde3802419d2870c09209656f8b2515be106c57f481ba7ae026240cc8251032206c642817d1c212096412817102da05d464b4825a88205bc0b98c8e903705ec8f38cd0903333148f38e048ec7159c2b18b048e4b1c943b1436b87120daa409c15f19991fee0b5816f18fd022604480b48fdf05e4660464f8b62193c3f78e82810f006c043934c8fef2a3420e8a728fe33a9480182991f79127e24f8a2a8fb72dfc5c08b7c8ea31d443ed47eb831606246dc46ef807e1bba3b1c7631bb6049c70147e58fca061c0c18ea08fcb3bc40c58e648fbb17dca49841d1b6d1d4606387508fb71d4406580c319991f56014802b004e321a3e6c55d0ace2a523dfcd8b0f7e3a323e5c3a508291efe0ca8f72888b376c70381951a6d10de22284368f7b07e40f68f428f733d642fe8f8e8f5f35b40c48e6c8f5335644718eb28e47031c39145f38be6087221bc88d086e358c0ca8e608deb1bd470647018e021c8a392c12b0e4907ce0f981f91e711c0606587008deb38042fe8e1280f7206c37a807a8f4b36b477c818f1d451e467ad8dad03123a8a3c6cf5b03063a8a3aec8bd1b823dd40c48eba8e0b1d74382478b818a02e46e7477180d221f23b5ce7103163c52354c6a914551d9e86786d70b3221223b2ccb51a12064c63d4763825a04ac0918e7c8bf301042fc475d8eba06140c18d328ebb376c0c78d36888b10dc222818d03163522152c29305491d463a880c1019233a23a8ccc1018a3d52390c7211af602e4660474d8e9a1d743a8473d8e7a36123aec0c5017e31c23a8cccd017236123a6c0c1019202ec63d47419dc636340c78e8e8e7b238c7b6472d9b9e06247624725826204946ef4723989a30646d446a98ac6527a32ec6a90cba34ca390c0c10176) (ReplayFast.packedGroup 6 0x4a4c94b88d6857f1c843498699095619dc22b92f925264a5c15f83250f3a033c571405b8b8e467c2a68007169a2c7402d903b133e001c3728a7a80b7001c2a68b1d0b8e467c5a688f509562be42218a7b296a1b944cf402f93721c84017861d122e14dc4dc802f18c6173430e8443082e171c81d8513233e153439083bf0cee12ac25484930996115c8eb91db25721fe483f846b0a160c9434b82ab00b64a4c21b450b85d24514894866b151111ae16d850a805f1c8428989b925721fe483f87ff0f0e124c33b83bf0d261a642e384dd005e19542a683a925f22d3c15f947d064a1e74931833908d618ac1cc9128805f137416d92c110061eac97c82bf005d144e0038513145914de4e087e48a2712ac4dc83bf0e4215342e3919f0a6e40ec30e84170cee001c249845723ae476c3da8697064a0ba451f914510221eac28947b58d3a4a4c94b8309086d14de4dc85c70e420efc25585790a6e17a417f94b5001218a229bc5c7233e15340038a3f000e282c4e786e512b900be01783248a17142c96043bf9372001c16d9529149a14dc3da861d082e286495c88010eda28e44fd833d012a0efa3daca190ab62b6229bca191372001c52685370c3a105c24992b910061eac2898a2e8a6f26e4255853710f62be229bc9b90e42001c52686990d26156c2e386770886186c5b883390caa4ae440087b50a6d2dc62d19263064a0afc97c45378a6e28e25b0c01b16c12b664fd8bc914712ace9108d2e952b0ba426649b980a60b6c4dc8a951452285495392c0952b001c0298a449373014c52348ed85fa25fa3dfd26715f11ab656c82f113711aa69b289208baf4624a1445d3a36a09421f8c6a908421d8a12cc25921c906a61488e3280a713dc029830b06320c540d484c3091247c41f892c500324e744768b3523422d1a0d4c48900a60c2c18c875c80a706a426084890bee175c0298c6d152a13dc559890880a717dc2eb86370a5e15ec9a8863d0c8a001c02986ad05cd014e2fb81a90bae14bc2bd800709d217dc2eb923b072e4d14a8f935100f2014c9b587bf0ba5014e0d485d7247617dca8f879d0912190c32280f916e2174c029890896e30e5c9a8863d25c62a540474affa0b608f41208da08baf06a426085d68e83392c688815f1e3509261248e268d1b3c4c684815f1c85175e34685d7028e44bc3a0848915d30c34571cae315d206440c98d6095d335dc0ca8e7695c7370475d818f1e352b4e51583a315d11c6605788d68baf1a342eb85f70e310d5e195837106ad1efe27b92d88baf1a343498ad30d1a19dc34985d70f7e27c697988d68f7f01fc3df45d78352175c26088d68baf19dc34686931322175c04287bf81ee055416392f88d1b17dc3df868d15c51f6e0af86308d1b12ac34691d70f7f1a343df8b6311e11efe0d4899111ba057c26086308e8312aca9a468d89121a3426081a88d1b17dc34688c7152a1d02346c5f70f7e1a340c18189152a35da346c5f71cee061454a8d60835317dc34681a918da547c1c08339111254ec6359115258e4cd402a89bc83531a341c083390bee0e4c57f81a916c6221c8b141a9aa760e0429785f7186631ac60294b703f601f49b887db0352133c269834f090a314a346c68d13e22dc41cb93cc96eb34a40bc8e5696e32dc43468b75276247425bac9f10d1a44bc0a1823296e327c4346912f028626f25b1c0d50f392d7686089bc968f32f465381911a212cd67258dfb0322379254ac409152927c634693b10f3a122459a89f1166a1a349d8879d11e221c40b988c6966b1a342fb8ae389ee54523f2c45721451a3634687e50d262b4a346c68d0fca1a641928007095601540d880cf13df412c76581951ba91f9657f88710d1a001c33b8055064a231c22b869715c619243f282c716691efe24489048d1b0c3433b8457132227bc349868d168e1efc4de4b4791ae4bcc4de49ef861a2bfc4f74b3581ee481a3b8c16f0cb904ae09587708e3b16e438e4535825a14d2001c681000514ee2db853a965f04e4a9a4a1b81aa286a11ac0f50469044e09181128f5b04fc597434b8bc20d2a33ec5d90f590d8633e836095ff13dc57f4b0f997a08bc7734b0b9baa3e440c28f3096130b0c1924aff895217dc9708ab315dd2bde7a78e9d031236824e0d4210586540c4e04aef932226f2005cda5001635340c58d7a95c71a5c5694adf82ba05645ce47bf8c9203dc11a46918f7e1a1c3484ad389564a5a3b0cf810ec23dea566c5c90b592b2e7288f2302be3482559c393153f037422848639456218ca864a9581a6544a545cc9d02f2376a511cc7102f234da4f9c23f19bd24f613889b083e707cc79b81f51ea11d8e3b18a2290fb33cc1dc83bb201121ae2cc859f04c51ee643e886b0f7120e6972881887af0f5c3f7d17f21c11bd649e8c0289731fbc4f985fd097220e40b5816f1a4d12e63f789f30bfa12e437a81791999295e0148ce09483351463f815f1ae9253e0b1894e9477006c8704a33a48a0b52518d50b1f2234bc0ac8f30944b334c1dd8f7a94472c3c5844a1ba6da4baa4f8d2f313e127be46388dd02de21c24eec9dd13de38524eec16f13b9284e47888dd02f221c249cc0c3018a3ff2106c20d1ed109be8d2826f127237ea4eac9d51fb51c8600382e6818f031c3904a0782e205b464d489985ce0c9a433c86702b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2282145d1230b160a2a573c4d509a22b9a613d0711cb634b4260815f1e5d307e66781791c1d305e72c8f8902d634aa22ed377020e11748514b539fbe00147ed49a193422d4a177ca43142e27dc26882ee981725741708948981348840c0823297f70b8c51049e585ba27925f8c2e314992fae5a5881297cf02743769435291e01c40378be58c3a178c2c04be388a60b0c72643e7887e171c1f34bdf994233ea5eed1710d4517be2f7826697b3156ca7a464f8ace193a5e9d35323c52f467b48d0502b23c325e7d0c104dd2f36697903102ee397223bcd11209605e472543598bda0d642b9945c827704ec97b41dd8bde07742ac428da8b60a3423b4bcb8c821a7a5bed3570d3519f61a8867c809b156c026471b88aa1c6a433c86716f90236046948887bb02748708ad925de0f742e3808307c12f165dd8bf6972338fc7b481571e191a963528f5a8c5b34145c89030863b0c743168cc702ae32425bece031986057c76949dd93ba2df48184bc387524e525dfc0d7276523c631888c702b223c25dec03900f52ee62ce85a30c292ede320869c976717f48334bb18c7218fc34e4bad8d8a3faa5d5cf051c6a057c67d4ba99b2645ca5d3ccef1c52057c77d4393872600525d2c09d0fdf0f7c3f747db91ba1f6c47846578cae510a5cfc59d0b460ea4a1b4b9d83de07e47dd4af1973a381a455c93b09911276578849c88a301d403684509097212c455449d95ce127457d450b8a1636f475b818f1e2d142e2858d7503223572506ca0d093a125450f4a0d941a126c50b4b9d9a6e064c6f34b9ba87649e23b5c76b1dbe3dbc0c88e8897332e645cd8eb5031e36ea5cdc1910326356a333c6671dc51b167d1822f19f50b2e3628f6f0d8a3b7c0c98d8681f34bb4165822501f200925cccd731e2a06547384b97831a064c7704b41818602f463c49a7934e4222445c88b02222382347c2792591192634a868f0c912bc624d849515e12cfe7718d8d03263dd2425c84b030e060c759484b9e26062c737476ba4e61daa362c6c51e2a06146dd46c5830e06346b94439887218dc2cd86c5222a043c59f884b16062e3461e484b829a0e0419c86370b361b144439347171a214c4254b3f933e10e2429cb41203d10e621c8853000e22b69c28a2a90a722b45cb8b3f25e6214a5cbc8ad167e23d422e811f014122b68a98439115a2cfc27f841107da4bcc9f68b95205a3d9c75790291a0240941bf80c90f6e1e7c04a94ac972b0b8c51648ada2a62cfc086437d86fa22b4a384b3f967e10e458190a308ba242c43188bd066a0ab40824b3f967e08dca7f4b9182e63da25c7c64d280d081e1038ad105f6294259fd1d127f22772581d3d91606136c59f4b8d945a0b7c4ed4b41a03a118c2328e3690972cfc55d884b16812e162348e5a87af037c1eb4b81852200023e3c1290f8d2b6606c83d68f8f04d473e41258262049475343d787ae1bb2370d0711d9611e483244398dc21f1c21c880315e6132431c86c08f8f200c370890b08722bcc26486390c7e22f4900807500da20a4228840716fe214ca9484d709a22b642e88abf0f8e2cda5bfd3ad21c108de11b817102ea34ba5bec9dd1f2205b472e4b71a9be1d725b7c5c928bd2d4616e89e08dc3200ca1289f28c47188c3704af387520eb42244ad989ae13445a846658cca48a2544c0d9258d1b8693d89ca8d5b1b8435649fb8b920d141f449a7831606346ad49a184e226824cec1271d1124be497849d092a269a497c99d0936264a21cc80313f610e4497890a94ef087c17f8c7c8873200c21c89fb885e13fa21cc4ff08720eb4264845d020e22f221cc4ff08724b1c2f3881921de03a41938611296127ce9bb881893832bcc55449b98c9a4aaa4cfcc6b18ca1414602492fa6ee506c40c48f589920eb427f480390065412476caf90d3521ee221843d00f120fe03a9198900753f47c685031f0d1efe2bb87be8ff716742d1861a877f179c21783bf0a991f2e3fd8d888f6b4b4430d47879c8e3c5c0af8d0c8dc30bd447646978bce14f232bc6570d2e08f41208c728d2f27cc63c46578cae057c34b823d0482359234bcd6b047e3baa32bc6571c3e08fc69f462b81f2088c37082d887770e041dd83b5173117e62d0859b287e185229bc0d3107d144e7608ecd0a823a72285c193032a39ca235ce671ad20624769441596f61c745b7437d86fa062c0c48dbc86fb3adc0c68d5c83c3358411f8e9c80b70e5c1c9861c805f0e041be837118a100260038415095200bc9b185a70c6e12ac33b846b0d3a15e402d8067091213dc004810f00ba00dc9d99396801316842d486450b36130416c830b061a186c004890880b7105433b802f0c6e11ac34e857903c216842d4859b095612a427c805b0c36002413291d7060e0c92235c69922691056173802f0b424c3420a810f09ee0174a898036882b014c2c782e6877f31dc20a42bf861610da13ac5e70f95016e18c830b121a010c020875c805f00bc25584a906320c2c02d8275125e17e4021875c80b700bc18c830b091213dc872875c805f13e400389b90e4200bc27482bf0c3a245c22b89c1099100be39089b9057e187448b853713720afc63185cd0c3a171c81d83bf0e4200bc02d919f0a9a12ac33b84cb08ae475c8ed82db08d6192c34b86b3064a1fe4174907f228a44a43358a7688d7) (ReplayFast.packedGroup 6 0x488235cc6b911ba18c40b08cc88dbf05a4265841725c62a64a938b8d0dbe4982378c25b01d20984063871905ce22ec378922091770f148b2925d1176132c61e8c270b0a1cda238c48308e213fa45dcc7d0b0a1cdc0dc47bd81aa20bc9798ae28e6f1f6c52186851a623ccc0af8e5e8e33459492e8785153e1024574425b84c24f7c12d46b994864984a4a4407880e2a7a12dc4c1018e05f4130925d16c2031c12d81c5098251348b282e716de0d0c1e2841903722b4c65583c98a062dd21e2d3b10f39096e26084c7289a03a41309165018e458c0be89fb05cd06e68388d2d02f2396a074c261078a03a40dc825b2442171c38c831e84b7035441792f315d106e606a9165079254fc1f1842f013903a61e2826122ca497445d85c501d252a4850870f063e12fc31a863703722f9429e41b9a4ba45948eb80dd107e32dc2f3840325d216042ac825b037215c2074c8bb0b8a0f141309165061a1cdc34b87fb0bf252d427f83e321961ae407481390f7903a6a5a80e88e6f22ec1e2826122ca49743c291d70e6e13947568ae28e6f1444a4686390e6e13241d6883e91e3253c64781671bdd22ee17383c5018e32b242cc05518810bce17988588f8f20fc8eb43c584c24f7c1e2449d93822c5a1e2c3c50982031c0be43c5a89a09848b2925d061a0b9c2e28345078a0fa65f2861a878b131c26083e922ca49743c293ed01ba53549cb84f710c627bc26a84d115ce12743138a5a856b01544f7426184c21f1c26080c7137909863e384c1289a0ad427b83c500264744a12941b00e2098421c82e70b920d148c347c7818e1f1c137489999c2332a3e3c2b50f8e101c430c0d916fe1bb23e3c861018e0c9c17387c70465218615a8861085e1bb2430c2b50bce14f444c445785ce22f215ac0c7056a130422b89bc8e6f51d45e14457856a509415a84c1098e513419391d105ce506c03888ba856b031c137873709fe115c15a8af308920f5426442b58e6e13fc22b80c711320ad43e3c4e5013a01c403793b10b0a11cc5218b3d0b2233048ff4761a51a48b43b04737818e1cdc13747bd891e4cfa39bc4ff0e6e036404e953f0fc91cde19384ff08ae1fec26482e70b8a13945f34719a96a0c1a377c9a105ea218215ac7e52921031e9bb8b4b018d03a61838ae2818f33dc07490c10f8e041c08489910042007c00c807500e60d0c0e280c71052074427b945111e2290c50e8b3d23fe4ac464c41d182124304083801900da1c62063c12100da01cc03a83250bee171465b85810bc6186c756883f018e33bc20182270472096c43181d1034e1bbc15a87bd19f21cda3e3ccf701d213a451841258f8e04944ce8f5e99f31ebc1b8837b1efd33de5a5845d064e33ce27282e68677196c19d4459834e1162677c52f075a3a5a074c0e90f5a43044f84c4d88ea13fa074c0e907890fc654c8c4d29e20fc44a14ceb80a601aa674c0db170d339e6988f9302b23cca5e8c3130616113a290c52117a1338e3ed8b5115313136626874099c3057c7054cdd864622f436a87f5248a02749778637178a47644f24cdba48a318c8c783dc99b3186c6064c8d81aa41da0a0c141055d2e9e6468ba6975b1ab45a88bac972f2e5c6c44cd5880e2b62626c9cb05da2782621cc4d18853316662906a999f0dfc8a78c48999b0fcc213471795321c5c3a04cc9a0563fb42fe90328efb0a647e245218a421df4771452182b6148264bcf611e06056467c438b8c3a186c1c585e306cd2f368078e3302f233e2452d37b02fb2f34664817d02f6326a0b4cc97114a05a40bd8dfa999334140bc8e3e992f3c3471f816320611fc664b87f11d560a4c7e34c0d981a52da4a8c95102c23b8a503c20d140e334c0bb8e14998f056c6fd4cc58bfa41ca452ce5d1e620584818416b82d62292661d53f0465330628494b31e5d32fe7138f5b02de400265dc1631ac532de30e86170bce112a65acaff1fe23eec1218dac996313044de4caf8cee0cd42484cad93ca2a62655cfb3200115c62b881de9953167c8934ca58c3618742f194ba8ae315c40f34ca19cee05646534c9d86ea0dec8284c999e5e05646964c8d991a05940bb8dec991b32340b08cae9287250c0b081651931325e3f88291051e3a52649d195202d322e0848107191301b49e44c6f82e605bc6374c879bbe387414c8e2a989b08f462644ab83f212aa0f5d0f31e8207ac79b4c8584821cda63fc5a7173d31ce6398cbe988334046208f0898fb33dc63e816702c6323263eccaf02f237b259ec3a3167931ee76b81631c0d31e61bf837320c131d6014802b1bf905ae0b58c9502b237d20b5c16b02ae32da639cc73191205646f44c7382d6055c65544ab83da3ba2095c37f06f23dda034c12b00d212aa4f2c2e313c91f1e09987c698e3292ca5f8a1890bf4bc442f471785ba1c5a255cf5f025b04b40988e0e884f0dfc213913f189112a625584a900f1316e7b18f0502ae38d262bcf0719fe057c71c4bf797262fda626c2411b29265651583a31329312e7e49017048636ca624c37f09451f763ee9492947b156c3f98a3c988733746d147dd8a021f7494a47ef81ae1fba620c15f1c7530f67198f0302be33e254cca991e1930ce7108ce302be3bba54cc94b1c7d1fde3fb8a98985f135c2688a7a985b135c26a8a6498573e345a58c269853057c72c48a18cda)) (q (ReplayFast.packedGroup 6 0x11761378421a1821d7220ac08305ca01ec17f830d06160cec1e490c1082a127c46b44158a9a13a21f8c46b07e235f40c78e7c87e306140c18d4e879301ec137433b946201ee19d807b0c8a16a404182d105ca13041e4805518d50f269bb83c1a69e546a19dc4c101060b0c15ac8a513e501ee260807a84b70b8c50541dd81ba43a20dcd25d22ea0c7a03dc07b114a01ec074c2370c5901ee26080e90632020c161807b27ba104c99682c904c6070c1f680cf0f3a2cbc3aa93ed062e4dec1728477179a06e41ce80551a5e3b2c8369065018a2e0203dc1dd01d20c5c18c925d22ca4dec04182c305ca01ec842858304b60ad402a887114862f340dc868520e90ad68b284fb153d096e8b284f925b501ee0748317063249748b2937b01060b0c1728477179a0f140dc825b00aa04d442e8e5d1a5e40046ea906d00521e2c0fc824106fe460403d8c850f3e0fb420e8c4d2a65096e3c282b483bb1304074831924ba459404182c305ca077499090850cf6470c13092db27da01541e081e504b507760748317063249748b2937b01060b0c16382c905ca0b6c19d804127da033c3aa8b2f265a4f740428413081a216c130861d0f3a06c413185af0a7e15440ee855b0242020c262815109ee29d4012864b06520cdc19c842103720f241f8841516be501c53e442188ee2f340dc8ecb1cba41b483280e5052231e423c87028677020c074831905ca01541e284c7098a49748b2808305860b1c32d92930842098430e833b0a9e54bc2384421a4ba45943c289ee87e30f4c0bc8e5308f23792177c2ef1c9a06340ca8a8b06f90bbe3e58c6f144509463338f2e811b3f544948eba8107020c177825119160234674852084a3020c860808d062a0c2c18c8c8b05de0b9c0848107132201cc03683f104fe10844148a31192e51fc25f86bb28a2339c3428a2b26be094421b442189ca11721f8c01900da0c641858279015a10da177d3770105089e6df86871ee5020e04682ef0106036c417822725e60c4c57142ef844e020c04680db0f3a0c6418d831324ba459429e82ef09f6421454f8583195a42841f842ef974e49748b28cad214216148b1873702fa2a642658943184e53c4456868518e21f7421084f705de2bea29ec08d01060c6411383130a7a503c656453d811a09e40418319044e0c4c38b4227811a4b941134459a06240bc281902a844f13040468083063205f2041c083044e0bce5c88951198e3852113c083011f13044ee4083811a0b9c04792e523a650d40418226811f32c4137408d811a023c6469355011e023417987f525e602748708019243214f485089e519ba1164431453d875214f203bc07500ee0aba31fd09f0d79115e7ba8e4b02ae3c6a179c08f011a07363fa91d0837b549c1798c0a818f4d54137408f811a4954046935504de023487784c1011e0c5c0be408f811a43bc658408d88ae06f43d6808f018e13e48b292db011a13ec9dd9221003a006c0418365039a0c7c29ec2e7044f139484f91e0839b459454f925d061a0c0c14a93e90b061ae20dec1bd0996031c27d845722ca023c54f84f925b6497404681cd210a160c5a587db132a309a0e6c0c709f6115c8b2808f153e4974046830d1696161467141bd818e13ec22b9165011e2a7c27c92db24ba02340de831f210a0b9c2c18b4b039a1f6c36b90cf132a168c865932f1731073631a863f227a1af20dec0c709f2115c8b284fb0a220d940478a9f25b602341868b4b246631f43ed8736811f115c8b2925d018e179404780d519b60272047c0c708ae023427d8227011e0c7c49791d719e620fa047c0c7011a115c27c9165044e179427d82e9061a0c0c369808f195214f42fc90ed09d1023e86584bd097e132c8e1916525b6475c02f813f274620fc047829513ca06f462b864b141a0732113c4fb044e0c7c7e0892f0c7e475c851883e844f0c3436994a913ca216409f822723ae1fea22bc325064e115c67980c7064e1b5427d8457129e4b1404684f905ce027404d86bb00da45fc08e8908932b290c9598b3c929f023406384fb064a0c0c13788bb893e227686088d6893f02d48fe80b288af023488a889d018e13ec27c83250daa1b4c51892c508ae2e7c036811d11ad115e88a8ad90992089c258863908ae082c40191e1270a127a44ec0c7064e227411582e6913b031c193892f064a1b4c18185e5011a13ec27c8395113a12fc45d83d52695227688a8ad9113924be2f2853d05cd22ee306826f285a22ec039810891770e541b2918f0b5a2554a4541cd945607341d1814f15752276229822707521fec41f8108844f44542648639090d0236113808d26f61bc626086dfa7be05f2130c5810c39023606384f909f6089c8b293dd26f6497426084c7061a4214046858327be459454f92db1426290c50e8b3d093606e2046d25d061a17cc5b0908503ce54bc8b292db0bca023402a825b88da265449790451ba206547634227864e2d8426084c7018e03a403f83250daa0c0c173809b044e54ec566408d8b8a54ec04640e9a6ee32c2063c261018e03a412d86f10e321b7a39bca4316a2315c342889c8e3345948509163078a49740d08585244205a42658ba70e6e30aa36fc6f104b603a4130916524ba0684063831f02d20ba425f84bd0dbe32b406a882f0f3a4bcc35c943f0b0611c42a5924525de) (ReplayFast.packedGroup 6 0x18dc31e869f0a1a146428f8317098613b427793dd06364deca9d8381067216842d4859b0c360c444f28c3b04ce214c3778c228a1b16a4322831706220b42261c5a70c8652aa241c4fb06c911ce51583a31671115e009845688e3150447f446b80c601848c7445d95be2fa40b98b8888af017c0824433840e311220ac4c108ed10368e18ae287c71fec84343df881a179c2048c770c350f56821850920910f3601e80390b7a366c2848d9c879318249f24361922a0a443be435d85ee0bc4528426182620982139c019023d024e3a1873504e5020e260826e806f34ac6148f2c8003000401b86450b52020c04982d7284a16842cd92e50a5e474403780710b021864606414187020ce4a0d94251111024e01b80010b521914041809305b20c2c2d0859b222a54fc66c409385864b949ef83c923a100de041800100f6024c01b83c3028218ec8ec83cc8283490c16b85a5044a49143f793bb1231024e01b82e5010500de0008c8b012601ec041916b006e0004979836107aa0f7c179925d01aa20bc0d8835d122651440a043df8002024c03d808307be035c519831305e50f7e01b800106c20f7c1ea809300f632a43da861d0bc60bcc8b2925d0b010f665ce8574879b488404e943512310d8627480368283163c3d2863111ba17f40b0903281270d8401b800101060c041ec87ad0302024c1e683df28f20f8c024814106490f6603d808306c20c0400092f30866020c0008361060201ec1ec83e3006e4214a9f8415064a01dc90784730b1d1056041800106c20c0403d83d907c64af497991d3058a006408b843686c3000403d92f306c21054219c0d5105e2b8a20ac3610002322c03d800125e6115c1d2cb3f031a061c6bb4361810600041b0830d05820c2c20a8c8b006e00041ea807b0106163c239807b00024bcc46b803707be0f541ed83b3115a0e9427f811d19de01d40398582882b00dc1b0800107be0f541ed83b300f64bcc12f8c8b115a0e9623a88d7034e2154246876086c3000403d92f32442027404d806d0032045c46b4037806e01ec0418361082a00dc03d8001010609241d2843301ae491483e443380f600dc00081690f5a4d541934415800201ec01b808326fa242a01bc083006e0c0403d8001257a0f641f1841523a60c641628019020a08ca20ac083000200dc180807b25e6105406a882f00aa028a20ac3250fea438400c920b04650f8e2f285c715b250ac30d43d9a4420274a1a83c98fea0c9201bc083000201ec604824919aa00dc1d288ab061a0e76645823284931f9427f407b80024f7c00092f300f61cb490d875c80f7020c1619377011d0006000864500f6020c2d482d705b20c3411ccba1180a05645f641b983720a441478c9f1cc6056473c41b984720a4c66f8f4502b23baa000c2491696000403d852080030924860808700f6020c0008301086e0c0495e849f0be2102420886d70c820b6438f87f50985000604190c100f628c42c788f700f643044c8947f2a16235c04182e505b60ba417f83090616127c64b86a507da102420881f90ea2241419d922b0372069c7478f81127e000219dc01b003e4aa4056424980f6020c124833b06c30c0495b433b8792497403d8083049245ac92a808706760c7c1aec0db04fd0cee92e807b01064bb48b581df24aa45940d082e906261c64041817d0b1e05f4265807b15322fc45ca85d1245242644088417083a1eac3ed825b0a1a160c8a08a0c8493020c1e4925d00f60c3411181c50632021c124833b043e0b64143924f166a2d1c0af8b0e86770c5c03d8083187a49741868223038a0c641ce9165067632ac2c78361249e0d7414392ac86c31d045718b35168e033c86584090822057c49c879d07da39dc7978b811e490d763c291c3091e12343ed8f970b050cee04182e500a902d61ec85ca811316b442d8088810f021c2f2807b01064c8418086410cf24adc16c859f016a459492e83190b02185a05ac083010e01ec95e83012642190416c859f044a02d41e490c1086d02d605a8849086602b2131c96f12ce126c4b441b994561a0c51686b30ff241fc3668a2e810f021c03d808304c606e4674813f020a475c1438ca905ad06e619d808300f6021c976826324ba45ac92a916503422e9c20a82d305aa06e431d86410c8e0a1c2d285ab044a09f43878361105e1e740d8849100be00941ae83e30996160454c874118562fc44a1868529c5105603d808306264bb492e81c506910cee1318b4b010e01ec041826322ca4b6c8b5816909961054169863b0e1e0cec54c8c270e822fec5f8849b29c5105603d80870106098c27f916525da49748b581df062610542f386970e1e171420186352916185a20ac4ff04c60c4c2a6807b010e13a40b4433b972a2a62131c07b010e1482130c127026a3a2212fd14b09fd08e67408ca302b239aa063cf5d1df9021e03d8083082a088c063916524ba0c6418b81c508d611743ea8c3d073a2b8c02080cf273e1e7411c90cb293614dc27f85e9043e098c043861d12760cea11cc04100f6092404182230bee10242088ca929e2098416c80cb0c82533c11c88ab04e6132c3998c27114e0dfc12f8ec088bb04fc08291d7050e1172235c785027232a4941811686774f1c24140c780f6031c19d445d99520b6219dc415064a09e403d808305ca0cec22e93f11091))) (q (q (ReplayFast.packedGroup 6 0x47a0a3c02d0d2a213a0a0c2e9074904b61008570821f1e040e0407f8a3e101a017c127005d01f609a812c80cb13945b74051817e22da024c3750d7d00d641c88bc805f07bc152402d809210cc017802d2a760152017c02f005a01241c083391112149c21f8238805f10cc01683810b42166c01a8527005e185429e83c0806b012401685a7222a23cc9de851f00fe05f2017c0650a5e15ec0168527072e17e2016c06507020ce42978533005e0184022804708d600b43d18c03124207145f7402d805e115c017805f00c600b4024806509760eec1bc82670a0a2392017c02f00920e0419c8889110e0364134402f805a10cc01780650a5e11cc26a8034805f10cc017802d00ca12c49d8926f00a2300c03e8c5909ee2bf203ec06507020ed42838ad280a3019460a403589a21172017c049005a0194297802f133e11ca017c02f00921bd2017c049005a01941c083390a5e14c42bd802f0766222421e86331746548c9ba8367133e05040f68a2b07462cec58c8c5306560d3c1a8807d1a862ffa017c049005a54ec4cf8b03086500b615880350a36019423580470086140402483810c6e550c1dd802d087e125c0a38c35005e136419e948d125500be009801100ca26d4477855f11cd00b61dd806508d6011c0228043070218f42d0854f03e200b4087955308c61bac402402d805e01441c0802d18c22f5c2528c508777550c032846b008e011402180490a5e319c60d8c4f17aa11c201ac2b100920e0419c8889086600d4261937d0775130e032852f118a23042af88be892f011c021806508d6550c0a38c35008a14bc46288c108ba125c37540358082011c01a804907020ce4444806508d631645d783b52a9e22d2158c0492a760ac21e0c065098652da158c3c10a360ac2261c0650a5e1d8c5838c2516190f06158804907020ce44448065222a13ac3f0933507811176032852f15d508e61c084330986019411c4433809231aa158c049056214340248529087e111c024911507834b1c1e042b1856210cc024845d21de4452286d3772229117602480650a5e15ec6358c3908b910ce02485a70b3614c4219944a88bb527458984db16a90126286851700ca0124235851500c617e42a78c6d008e01149c4845c8a9f550c032846b008e010c2978901124e24b46128c3480930124286c065000110b616c82e683db07b460881f918250e4e20493b68093145c28a8048856301941c08339178e08e6a5b810f80ca14bc57682388093138c28c804880ff0c5c18c810e8093130403f80490a1909ae48888f680ff012403f9347180a30fc0ad8bec80ff130403f423980ca14bc5a1407f8aa20126260823900ca16842d4807f26aa043c9ac80d726d654dc03a80730bf20124185826a821f01942d0859b0a5e186c2bd951c80ff153c26085a90c8a0e4c1d9807f021e14040328381067216842cd852f0c3615ec6368a4318724dcca9681f1056200f44928bf918390ac6032852f0b42166c30d857b18da0ac41c0802d00b21e0c2168c5c8a9f01942d0859b0a5e50d46c0861b098213ac2bd8c6d148630e498a89088a7b0ed462e44c388c63192252c4630d7d0de61bc838088bb0e0419c852f181e1aa2219d34722290026253800887270b9c18582d883db07bc0f68c2086f3118c2348bc0856301f45fe80cb17e5051e1c088b911c20cf447e4141856230dc5ff410f87020de41bd8c5480ff4e2c7e14065821e10cc032814723ae10cc0328147021e4a6c087843300ca2d8c03f85a10b36186c0328433021e18f42d486450a5e14cc31b81c724ba1e74a8b88e3019e1a74188821d05a250345d6407f88660194087800907261684032859b0632186c0328433021e18f4297863724ba0c5ca8b869c80cb10cc4c8814108ba54fc2528433021e0194004808f0aa10196a80863d0c6e019434e8433021e0e0419c84c300fe130485d881a89871544979883d0c7a168426184fe80cb0194252c99108650196a80843326c2043c32184a5091200243ec855100ca1304446406588660e5c31e85a10b3618dc9be8d8100ca186ca8f92c7013200648868908894b10cc0878381067216842cd852f01fa545c30d84a51112506c88a44a58c7a1684a1a87e309fe130436b830b0aa110ce60393550c7a18dc34f8433094a01c402e80dd15ea46da252c10f0c7a18dc83b869e886710cc0a0c3c102824452219c4332a7e1172219c4c10aa24d7c31b863d0d3e1a6c08785a90c8a129427c830905b210ca252c55110ca18f42d084a509870c2436b44a58a5e14c49e1810f09fe4bcc01a42b1826a04cc5fa426798be2ffa087c267021e0ac222ec4c110c9043e22e83810672129428a851b11124df408744a5894a16a422e864505ae18dc31e869f06120b62252c267098601fc9c186370c7a1a6c2d0859b25ca186ca8f91d088bb18dc2a7863d0a2a1a7c9aa86370a9e18f428a869f0a7a099c2a883150a7a099c2a8863d0c6e153c28a869b0a2e11742d0859b0c360b9ca8f84a48aa32f145dd8bdb02c22ed2252c4a50139153e29e82670d8d14f622e84c10281130e31e85a10a5e18dc34d85290d3e0e545d18a890576484a22ec2670563130c22e8515056114365c98bf7171605945ed42b190ca18dc31e82b088bb11745c58c0102ce2f6a261c26709820f0431e8637266a43bc34f42678a3a) (ReplayFast.packedGroup 6 0x25c410d84fb14e649d4394909103a104c606f830304da0ba44e58131000e25c410d85d509f629cc05292750e5e07643bc87df09de1fdc1fc858b0c06156c1a5826b152d04c627788ad1396037c187830b06060c4c13682e9026216342d785870b1616d42d881ab09fa085c4b88a730fee029493a914307f1085e36184e514bd06ae4e582e906260c0c18780df026216c40358217152229b44b58a7f21ca02948e4413184da04c427d81aa842f13f40358a9114fe126ca6841ab939629b44b585e1014a10744194131939609b409889711536086c2ea85670c021f5c3e987b30e4e1a2c93a8a8509fa29ca098c9cb026225bc2ea826d0356180430290830ab61f3420e8a63289e29c42e490f4835725bc10d826d0fa61c9c93a84fb14e104c64e58567042e207440f84f912ce098c035866320e63e34806864f237e04c40d581f50cc1085e2b3826d0baa18043eb87d30f661c9c136868b043649d453440df860226ec187830b06060c0418980df000e085c11c8083052a0a344f042958ae214a211cc9e109f219cc1368238851b129c035423980d61a7c351864b0ab608e42ad826d157e25dc50785d5225a132c40184fb268108e61468979158e2b042ea8238851b276c93487930f1e1f148b693f513062b542ea84608473133c896421781be0a7c187830b06060c4c13e827b042e247c04185711245085e14f80df06020c4c181830b061e08e44ef90dd04f609f410b86a30aee0a5486082bd09fa32bc85a828d06cd0af64a489db13b2275c0e98111092a3a6214ac27d01be0a7c18786a315f219cc34f8313235a179414a4253a2a6092a10bc4a91292276c4ec89d703a6176c10b92690f2e11aa11cc27b04fa17942b6943107424f9c12983890952008c24140df861e0c2c18183010626037c11c89df066613e427d82bc8667094c27c801f023e13ec5b081c4857b19e42f2944f0ab20ccc2b78365051b0e7c1e4423989de14fc86e823906160c0c180828d26262602146c4f90a7e4374187830b06060c04189828d03a6176c7a78fc5042e11ac3959123048a1a147f0926515ee3a743bf82bc851b25ec4bc849b0962169a06fc4f9060208e4189830306160c3c1d190dd0dc613bc88582c5023a037c3bf8be10a41037e4ef828d01be12da146caf7127e27240e9898112f625fc4bc8507051912de4ef84b709e613d428d80050a26277c4c08ac5156a074c0528d988a27534c358868521c512de87494d315ee1ac42a089d487470c4c180830306160c3c2f58679074612dc4fc944f04a6007c3288b6111ad12de18186e3237d08e636982390daa430414ac24b09f2454a125c30b062622f45e8853d286908e6185830306020c4c11c8adb0a2613e425b800084730c4c18083030616092c2e984f9096e0a5427d86d1089208e426084b110064e1225bc4f5010630c437182c5096e519c29445d395ae13e4277806b158e2b3c08891bc84970c4c18083030616092c4ef85eb0746252428984f909f62b1ca638ab68a2752a404180008747439406880ad0822006c7cb424b86060c044a481d30a7e4374181831304da0ba41d1809f0efe4394125855b08223d3c28982bd83063bb214fc30306020c4c0218041008a53b414f89df10460e8c43f429f861e0c2c181831305d2174c14f82bd000e0b8444f42bda9da0a7c44a804100860184031889b0b0222442af86b0853f53b42fc82bd053e1856418808b104d0af6498808b11d10a7e10d82830cde074c2ed846b0e561ca439d9091053e455c0228041057917e614194ed008a010400382e1126620d433781d30bb6086c235872b0e521cec848829f22ae0af615e818f1af1174e021831306160104501446b86420c9c17491a6885f0b94a5443bf885e11ac2e383a926460efc45784f721a5173e86b80008b97020c294449794ee52d420084968b7b05d48d445ad800e0002296c52d0cda1c6c3f9424d8f861bec0ec818f049916a610d866d03a61ff22d3c1111d92189c27d915302323e3479785a1830a374a2cdcaff1fe1163e14189468b0b080ca11458386421dfc19345758c3a4efc19345178a2e1a7a2b8cbdd064d158e336867c8aa3486c1ef454f861e0c5416843df96120c9a016c02d07bd0f2601683c8810f00b4043425f805a097a044c02d0111151e01694648a8b00b4a39453d805a1fba09dc02d027514e60168ba487bb00b41ee4537805a1922299c02d28250f5e01683d6877f00b41df4531805a52c2297c02d11d5149e01687668a4700b4a1b4517805a213a286c02d10b514160168b4e898700b429b44bb805a50aa252c02d252d121e0168486892f00b48b44473805a2cca238c02d21d90886016822088d700b46d3445d805a45fa07bc02d01ed10f601692ee80af00b402b4433805a20220d9c02d0365101e01685ac8107138404143ef814a086c45943c18a4644243f943bb85ee49b21dac8bb251a0f6c13743a589823b8a1d1c1d315ed0e062cf85a50c2907066c081c086f314e440742b1a2a61d720e0c1c1086d0a363268b5b0ffe1ecc35385cf0ac60a342a242a58ba2151c449426b8aba2a4a134d0e5005a03442e9426785861d7211cc6f31222212a0f8c3ef16b5071613588d68107071404141d194aa053c92641c589da13040e84083838a020a0f6c63b1795071627584c11b02235c0e0c11d28b2)) (q (ReplayFast.packedGroup 6 0x21c02280410a320f24236831905c6312a1e4c1b9010e137447d43a189d608ae481821d842e130411583a109da021c26e88cb074213b4275821d087e0f2210ec08709be08744f688b50cd21774364880b22da021c26f821d042e053444088bf0b7a425a1d0c0870742135c0b843a1842e0996260822b8082010c086421d842e06e4043805d0022087448e84d70456026446481a709820254668422b8372462c46d8087043a247426b82170026004402081550752069c2828837014a13046c4421d80be01740308063043a171c21f84e12766517a10ec1b90082085c04388c909be010c10e84c106f908760dc8217002600440aa80871192137c020804305860b8c260942e8373017c02e8041008613bc0d888d709de017c02e81b1000246bc009801102aa0b0c26090e108ae2062045c5e5080d021e02e8011011621d4003842f21c2138c043408b8116001c0dc408b811606e602e801121c222c416e805f002604141738155089e23c40a781b10a323c22045c08b1076017400890e110820b74030805f055e004c0aa8105008a0104021821d0fe206e418c82ed0cae18520dcc045008606e4433421d80ba004487080610026055402f810500c62f4418394ed0b0208aa045c841043a09944a288a3000e250404588fa84cb011c1328681000e0e841ea87e912650996000804104f201142f482650b56167c009801102aa0fbc271863e87eb3a747ed84791fc10fbe44f891b11610f9e02380430dc10f5644d8007113d0f2e020802f008e010c97e8ec087930104023922d005e010c4e4818907e63b02181c0450082529210bc041042d08762f294ed0082018413c830304390bc629b94d8857703d44128154847746c417887732122455a0ebc36b25be1a6a0cec23b03ae292415d86c305b606744f1814f079228ac27784ed1496282417a84eb143e1b9c5e943c98a02000215dc1d7149207c6271800083af0004277800109da00042758a09033a278c52582f50002287c8f1880f21fe21bc0eb89f703e21f3c21f895b043649d413682bb0c3a178c51e41f1949606744f182f5149628245218a1f23c6202c8b681f083af06744f182f523c6202c84881d705be164a0ebc19d13c60bd48f1880f0bba52f20cec00109de292c0ce8a4303ae29241fa87f903e10af65778528833b08ec2768a09033a125c4ad419d9496177c17e81d71492067415e815d02b613ac50f9409101645b446f8a34857b029417e89cd250a2044388819f022213ac50f419d814a292c2ef82fd09d6287c4e6940902222044388819c83af075c02741f1942e13740f842b98e7a1fac3d442a38bea1dba14fc3d51ee90a567ba88471e3509d60678b86838b1514298417189ba283a089c3bf09fd00be0898db5005e36340b684571a8d00be0178daf008a36840218d6106360c440738dc103362bfcaa04113805e36bc18b8d8d022600bc6d780431ac2004c9058d470316055c6e087b11aed044e089802f1b5e010c0b883090eb905c60898d8d190205c46da4113990200bc6d780130226482c6a34113805e36bc18b81771b6900be22b8d47008635840178045038a044c0938da103de0a8a017c0431ac2011c6e584791ba611d40228da1052a09d43a1802f0d0221b213ac0471b96373c1b980450086071440a8d6108f2374c6d081ef024e217415c91811b1a1474447841f084a108c442889704ea220214ac0431ac2011c6e584791ba611d402f80630a3612ca0c8d2f30a41039e14f8f5b01ce3a8c14a83c90f4a3be40c88ff1019e0c345c382bd1fd90f2614f8f5b0982400414a8055000e01ea1d1c01909150e7e2a5840f25bd0cce31c90a28663102426140e782720a540d880e7061a3fc49f18ef9019e064c6d640e79fda4f8c77c80e7057b058471340e781ce4baa14ac2bd1d460a54195900102c63be419983308657146404142bd8662146428f8333200214747ff839f1c4e0e8c1958ff71ffa3be415e83e713da0f241e588f287cf0ecc1dc8a1b19d90cae7fe81291df2042c6a8832b0f4a3fe49e883c887473be41d183c982ce33b21d1c4791ff2042c9e887a4873f0ccc77c816320010cce9bd8e270a3240040bc93df19d90cc614f8f5a857b0af414f8f5b26f6042c3d284f12a7a526a15ed0c11d450a7e0d082bd0f1a1e449798ced02e60a7a15ec1a1218232fc260856a853f13048004295a182389a146c0e5259e1be2135c6130a51098e05082c3285d094e5ab9145169908d6a16836683a3171c2f384bb0a99035e27085c7087e035ca5794610a5203540e881ad0f7d035ea3081d1087e171c25384af075252bc27083310f7e4cc4264805701ae08d42ba42178086235a098c67302623f020e8c1d10f021b6421f8bb909c20f9c02f806100c62efa0e8c6d9087e138429484ad17720f9c2e383e1068a00748e941c59b420a4c6b041318daa13e410b84f903a206ac27d80070262037c18181c5029a094a0e2c4fb06260712129ca0b12ba0fbc510423991a6132210bd0c104a5074606f830f06160c0c18982e109f2085c11c814d0b06074211cc4fb0389085e27c811f023a006403680ad1ed250540e8cf0d22a6280a098c30309f6439409880df061607444a380a5137d074616f8db4835713bc000413181be0c2c181830105d204c42f2827d0356001c27785c5162a148c04341ab84da) (q (ReplayFast.packedGroup 6 0x3b940e18eea824300ec1538111259626443b540cb8196055c18e90c11eea060c0ac8ca28197055c45680cb2182470c09c81b101ff033c07f40cba2ca1a0457180cf170e06c483b879d02420cc4346815b007605946488cf11a1600a40b0837f17560c6467281f9019605b452b41658076009c0b2815f018a2eac7228e2b06320dfc71191b903f205b608892ca82b737840af8ca282af1ef49798157086e00dc08e8c89023d055e86087ad086d00de01b843709120b2c07f800102ae001c0ad8187031a34d40b78d75141e13a423383db1ad9056e003843709120b2c5788a0f08ce11945cb84e907b63b640c98d8282af00dc7ba815b02ae061469f415b806e06ec00080ff086e1224165848f1be2056c32c851682b7283c274846707b63c3a09ac42302b605b46f840ff806e09ba04bc09705f60bdc4d8409792d20bf45474037a4ba45940008681000e025c004831706320154571848d105e1e1406a80ff0f0e3bdc5208acb006e234463e8c790482064c1f981f9026a2ef465c40ff88ea13a41d98883141e081c07f81351bda34f40c98e2a840f02dc10384312886064c7798ccd1de9081e05b8741040e1d9417a84a306ea3c840c98dc685eb1e843a282f503f20aa217aceff02be38b2103c37f1892109c3cf83fd10ba30f40fc87e6812f0004003916524ba13e45078055012e142c27482f501aa085c1ed8a3317320f94103949720210bd627c82f520ee1e741f28bab040e07b416943e5800e2e5217ac00724ba13e406d8b951756081c16a916b12aa310c4d882fb12d1025e000800700aa459492e84f9105e1e1406a80db089e13a421c84bf012e217c1f285c7171a2eac61986ad127a0bd417e8032889f53845208c41032632e40bb8df6887345941a2841f8042493a1a5c153004906266538c810312334a136c5250105072627d90d7156e2b5c2f2894903922aa406b8acf09f211c45638215157e17843398fc105d2125422a826d0ab615b498189de84db02942f28c6322f609b420b927506961cac20f89de839313e456a84ef158e2adc5678789157d043e26a84ef1159037e2ad856d29f6277a019c4eb0066012e340800080672604003898301be25dc21c897f09d6035c1338979010625cc22a84d9006610d42e583ef039225f2019c977087225fc275897908aa00cc4c294b912c2012c1838493021d10e600389830066261497f87f920fe45444b0410f84ce043c2e540df930225ec4b08977006626140038983253e202c8b691e4806710e44bf897d089e1b54277897b09f625d427c80df12ee25844bc878924d225cc3c9803318c621bc5ec443989f213bc4bd84fb087225d2227c4fb12ea13bc4bd91af12fe13e421cc979000e260c0ed897680eb43044c88109020e124403a9216837706ec3678c7a88473b5c0b08e0686bf17b41af441f848e228220dc4f913d904666e790cb0232480c38343f98222189c7648f8d023e047498a9153003201b48908f2f015a16821f7c2670c3a14a413e827b00a10f9e65481992a1d0f5616c82d3063232a21e5c27d039d0aee09e821c8023004415d4199802206621e4c011095103e600880f8878f004445543a1802223b21a6c01108710cce008887a8607004431540978022025a087c011021d099e008878084cb00448c2422b802221da10ec0111185085e00893ca83c300441a641cf80222be20dcc0110c3d05d60088aae82ab00440e7408780222a0a03cc0111335019600893a680c7004449d4061802224da02fc01112690176008854880a3004448f40498022243a023c0111219010e008890a8083004447c402580220092017c01100f1005e008884480273b2474785091d89004602f805d00c2018c9d9805f00ba005c0d880130082010c0088437098204140174011808e005c02e801100be06c42608045858603a2008c05f00ba005c0d88013002201040218044808f017c02e80170362085a00bc049002600440208043002e01160aa88d6802f005c28a80490082010c02288d7266a2772022c0490082010c1338050805f004c0088453008a055200bc0170092011c00980110082010c46b9223005e1d740aa84c103120b0c08681751d61005e02480410086235c024801704c901460248216802f005c275890709ba2382022c0410086114c40c82c305dd005e2658017008a012402f805d00c2018c22b93b308a50116024804500ba004c00880410086055427584ed119a240402880991172106c15c82c30f71014600980110b82055200bc4cb008a017400b806309da113402885c9068a5322028c04500ba018c22683332469012628f85190a3a13ac276885100920f9c02884dd1196222c1e5405191b2227c08883ca8093115c02e8011002e018c1a290e100ca011c020804307ce10641e98b75116a05e41e340458456087402380450082010c02883110626147428c851f005e039c1ec80bd009241b48388fe320ca3b2c80783f30cfd0126028821d0626011418883d901ce0104023822b0a3e1fec84388790a3a140404384dd104e010401780bd008e011402180a503c208fc40b8fdb00923f82028c3030456087428f85190a3a06e417e822b0a02021c0238041008600bc4f7904920863aec81f84dd09be0142181c21d03720e8418181a10082010c4158ae3029a483441041b98372087418188370456) (ReplayFast.packedGroup 6 0x406080815f800e039400041018632048a060c31901b60c6c18980c10202057c02c816d27c6493c00c80f1015a0b4c7e28f031b5e0acc121894882db0c4c18d8319018204040af816c829b19cc0a6842a82db1df4754415f8402436499c908507f50406060810082b707b431d8641029b078434e410186360c640ad8ea905323f1412a81951b5d03060a680c102020c640ad829102be4f7c0bb8ca682bf0c640a6815b05220c6c189891504aa2b8a0add3e3238645ac8ef82fb05da279a0a6c28f05220c64189814d26720e6410082f712be4adc9f18e9c829b0bb417b89488203040407280db105d04061898e4b1bca0c6c0d440e586320c6c18981a1035a03940848101267208040ba814d27c601640af817b02b6321c0b68e1f052637820b6c291051e37720adc4ef09d613b40ad415f8626036c18c80e5020249e4195817527c627ba090d0171d5e06546d9410181ca0c6418980c10242040427781bc824313bc06083190656057c0b681ad02120394189812082db1b0c360859d0c7252aa0afc0c1035a042418992e501fd056e4e189d1128e26fc3348dc882b349141ee41018202038a0abd3df146504a61698287249d04860de81208247279402c41219e36058472541018656501207fcd1102ee392a076c52715c5039607284e3035a0c640728109186248840be40e5863203044f2916b27be4dec061c32b02f9030618c8058817f19c439c40b9a5e602e205ec14327fd02e640980b9146102ee33b80090d3d02e60678b8709da46d4479405980b201fc05d8f6880ff01640608db5017e02e405e902b1a0a3fb428f80c310c2459403f40c38c160f5a060d2f300b23414062902b0812147c8b284c280b305640b680c108b201646da80c31d62063c09440c180b2030c501816d0a0204840ad80c1204e0e1c0ac902f01863ac40768e3f01ca048c06e844b076603fc23a849921be0d948118329067e1d4c37e810081ff05b428080c1204e077406e815b02b240bc0618eb101da38fc091803b01fe055c83b900503f207f47f6861320650306090805902da14040ac902f01863ac40768e3f024600ec1ba847902b6055c0c180dd0182408c3e383b30e2a1d643cd815e82b7105c0ac902f01da38fca3d846508ce40c41e78280824301646da8159205e030c75880ed1c7e063c786812108ca056a090c059018605648178eb10806409c23c83ed01da38fc0908a0301ba05b428081230076055c060902306a61d7c3cc815f809612820abc02900964ad2090c159205e0dd4201902681830e34090405982da0564060902700b211642608f0d25e6057c682412183d204840a2802e80b3056481780c31d6214040768409258a0cc4682838d072a51ec02c40c182da05640618eb102ae3da48dd93ed0181057e076815f1c7d05b60ac902f01da030c758816d08f2409c0c3818502af03b471f93d10eaa055a0c3c0c3030636d475880ed031e1bc478641838186280a0b6c0c31d62061c0c18db5140606540b6418381da060c97980cf02fa146483b418781fe056481780c31d6203b471f8123005200ec0908dc525961194a5f832b206103fe0ac902f01da0dfc1bd838301fe40ac811903327f60f441e7817c82db0c4480d415982b214740b64185a5e608320b6c0c302da280c0c1c0ed25e6281a0b6c0c31d621e741e280cf000e36d402a818f025240c20adc4c1206103b60ac80c31d62056c78680ed019e063c6da40ed81da2e0c0ac40ed81da3414818815b02ce3c32076c15b02b21eb450d92eb01da2d120b2c52523ad056e9bd815982b2030c26080e925e6280a0accf0d1ed2030c0c18eb08183060c78640bb818202ec682415792963c32061c15727c6030a0abc0c3218238fc7868169129603544164121a00a07d40908fa48253130478640c3a182023e04782f280b304a423c902320660ddc013803b01863fb40ac83410eb61d5c3a9875f06ae0d4c29f85410aca0fb47e5815700b1056601d9033204611e409480c31fda124c1bb802702b21d7c3cc84a1292a15a436d80c106363da20acc0c31fda0ddc013835706a614fc2a0855f0ac20fb47e592b502af320c05c8db481870ddc01380c303f61ba436d92b50eb21d7c1a0855f06ad02ee05d92f31b69048680281ef03863f2a08fc3890a3a121400a40ff86ea0dec813832d2045032e26485a3075a503427f40c788f605bc0bd8f62807309549644037a6ee007e00f8b4b019600e4735801f22ca497445686811be2031c97980d5191a085c77e8b99006e31fc07f8f110f6e11e43d08a7d0e8a0a4c29a8eeb1dca07fc0da886127d64ed207fc0d525e600dc8b2925d042e323463f86a3066a0e7c29c84c8818f032c01c8e6b1be2048c014803b003e45944568681196605dc0bc8f051e2e0c5c18c8efd1de207e406180c7019e1e7478a86a301fe3c4408f8eeb05260a9c1bf837b1e263c3c1e78404823f4f1c2a9802308220d9a07fc123005200ec1ba8c46818f2b8c01cc01f22ca497486091c3027206c403280fe803f032c45686811dae06940d180c7218237c418e81bb00524bcc6b58039006e21540e09315023a047c16583db00e601b400f80191e1e14e48e9846706f643ec77884ab22a9031e76b81a3034a1a0421b8e6b25e632cc18e802726aa031c0ab812106de0cc44c8884b06fe1daa0abc1f503de))))) (q (q (q (ReplayFast.packedGroup 6 0x53c61691dc802b005c13391af062200ac30e86a300b64ebc27e8014817f005c13391af0622068417485e50056001c2a685c70c3603743ce842b00aa192c4e7814f05c2477488f85b914d901fe03f841b00fe02fc141801704ce46bc186831103420ba42f2806721ae00ac00385c718c6186c8cf85790aee52ec3c2814f00aa302c15b8fe70e9e1c240bf8621045e3e8205fd0d709f2259a03fc01704ce46bc17485e521ae001c03f896312e225ac4b485c70752194c2dc8407042a163c36e407f802e11d48e18267235e0c3403390d7000e04440a78055181639a42608eae802f435c003801709de13e406f807f13da02fc4c6896313162624329852b239627aa05fc0bf002e019c27c807f13da04cc06f800701fe040416f8283025e2c4207fc0bf01be005c27c807f13da04cc33984ef235e0ba400380ff14ca297c5308a5d0cda0d4408988df0ffe091c85b89ea822701fc277801714ba001c61640ff8436427407f81110e962c44582829d0b721d1a05fc01721ae13e403f89ed0266037c27d898714b202fc07f8ae080ff04cc06f90d709f213ec277807f017e046c58f898f164e03fc53540bf89f6019c0038b2c80ff037c277806721ae001c05f852b0b7601fc5c6811305be257203fc0bf0266037c86b84f909f613bc00b8007026204f42ad8a0f17922d7c03f89af01fe2dca09ec133026202fc86b84f909f613bc00b91af005618749fe883f023a51b40a68071141e04f419e92c70f5d05369a5813d907e4a9435183090212281a09ac45b066d04ce86b84f909f613bc00b85e5005615b4a2e8e910c3a0e1c1b2844b0046150a098c0df017e16ec29581130736435c27c8007026226a44db85d90afa1de42ab413181be02fc2dd852b0226435c27c865309a61adc40087f90eda1ddc85983bd026215f44c9413181be435c93b896c82270e6c355821b236217843e440bf8226037c35590d709f213bc8d782e90432170c08d8a8716b226ac2cb8111017e072c5b4411b81be2a548d7411381be001c16f8a3681bf019c86b84f90ce613ec2778017235e0ba401580070bee25240e4811b022616fc5298ac915862ac426981112362029406f87750ee61dec30e829d0ed245b438993fd107e42b435b819f023a08c446a41138236019c00389e50225046e03390d7129213e427d84ef002e46bc174802b149e2a744f6811b0ada01444ef87c10f86074c1a8877903b24fba08dca4f13da04444a48a9d014a18749fe883f023a3582089c067000e17dc0e484f909f613bc089855b0ada2f244ef8a0f155a53ec55c411380ce001c2fb81c921ae13e427d84ef002e46bc015861d27fa51b441f811d254a1a8c18489d709b20cf4a1784c10f5d01462ad856d29cd005e01585e50b8e186c2218c630aee005c0338721064d00ae098802a808300fc01e8fda806718ec5db402b8056014403d827d04f600cc02086f6805700cc015807b04fa09ec0208112822b049c14640ff85ee16a207cc0d3072503d609a8c5a818f031c64940f197c6206204bc2c1012d0176209805c81db008c1af40e5819e2e0a065c51f03b9032618f807b0641025e16780f880bb0344297405180a2264404b807b00660c84064827b005609f4020827900a24994065809700f600cc19080c9005609f413d804100a2499439285f7022613fc04e83ed0bce0ffc021805d0b0618443a686b129a621740c489c928d207f401383b724f9032e304860f0866235c167825e8193039404bc051005609ec003830b012e0aec9d4813d0796046c1c080f10859025e04b85e700f60c2c3ae830b04fa09ec03d8033008200ac13c921f08e6183c065409784fa09ec03d8033008200ac27f405180f609f413d8033008200ac13c834d0d460c2c30486130c1e200c028829b097600dc726405180f600cc35186131006183c304827d04f60104015834d061609e425d8097006e2f8a020c051010609ac351403384fa005c2bb803307022ee4156830f062a010499c82d105aa18ec320864701ea0e848be834a80830c540724033855a0c54015827b000e01ec03c821d066613a41a6402b84f609f400386770792010418a830f002e0ab41d0863b00560e1c467805913ca486c169402b8cee09f413d83c900820ab41d0863b04f2005c1ad90d90aee0c3c18a835509d611d4003807b07020b44076802b04a20a7c8dd952702020acc17c803280571a0414d8b8d20263d8c80a8fa31f8e406409980c9005607dc01e862e81db13049aa8034808309ec13e83c904f201ec35193e70c12183c07680ff06421a8ca5d81ed06aa04541648545037e010208ac721064103fe13d827d07921a8c30493e7066a19dc0ac84f700f601d413740ed84f609f41e486a30c1e073c30480ed022a06cc13e827b07921a8c0e7833501da1f648608609049503b613d827d07921a8c0e793e70aee01ec246814b09ee08d2072c007024503062e383e080ff2594546407b80f6036c0728b8706324b94260817c80f701ec072831301b606c409c807f0c6a03b203fc07b01ca0c6c0a6800080f70c6403f80c102be040418d80db01ca2e1c18c815f00fe0c4c0ab8bf101fe0e6491f916b02b601ea080c2dd05c62952060c0e501b62e1c06040cb9762032a046c3610119030618c831b06260304080812900fe023412782d527be03fa094d3e30251) (ReplayFast.packedGroup 6 0x1de2fb845080cb140c2328a0e808f059c0b18c9a802f005c9ef801726f60c5c03b807b008e0f9c03283112236005c9bd83170c3a01e40038267235e051c0438bf107321304003805529c1021e1338007098201540904079802e4dec18b807880ef05940be40478132005c9bd807b008e022c04380768117147c8eb4087862e0c4499c820900f60d2203cc0c3000101dea2684c1098a284c06d82f0808f005c9f1831701d601e4003831100f6495c0439339008e01da043cb6103be01de10480f280cb005c18b92f301164cb200bc01725e6005c06a808704ca03ac0cc806506223234070807724421464a1440e180f60c4407b819b002e03540718317146603bc07040f7802e035404380eb00ca28ec1578573267503be0de859b1815026607582ae810f038c00b80ef01d60c5c646807b010e0c5c06a8311146601649aa809880ef503403b4099a4c223740b08630810f03540b2808701320064082816881df005c646807b01de1b6491040ef802e323413394d881c7005c07b8c8c802f038c0678317002e0c4402c89e502522b8a071c0e1002e0c5c18880e281d703bc92e80eb01ef0c5c00b8c31244103ce4e58bdf1d2608bc7f58e9f05323eda077c06f062e4f7c9bd93a102f903ae15587f5062e0c4402c80e393ca04a45cd8ae2802f0c5c03d800700ee0abc3fa925d04060844618810900b2038c00b87db02ea2d4200bc165089a0f0c36080170c6a4eaa071d4a902ca06e200bc9e500f606845a8857b0fb6250c0b280170ec5038618b805880f301e4045c31100f6022c10f80e3055e0384023819a81c701bc2c2408ba89a2d8403d83110412038c83b916524ba475c06787f5011617cc0cd8ba9000e078c87d89e50cea17bc29880f71fda1a541a28055001a1b1427488710c45038e9bd805913ca138c0be40e180f60c441578007019e038403c9423043e0142070c2af000e011c028408b862201ec157886b1b26011c067802f00f22d849ee835903c501e6157800722d60142023c07b06224ce40ef81e3043e45ac2f793dd019e0d640174035a1de482c07582d2805700ac4c8803501c201ec4de403584fa4914a1a90e10756171c045803506164b94070807b0056011c0dd8279078e038a023c14326d500d601580e104f601ec01a8143008e08741c78397177201e4060943480f300ac03d80e1006a4cd442b402b81c209ec015807b000214a4308843f0dda182c03c80f300f600d42298315029603bc26381c481e701ec015800101c214a4860827927fa10fc3769377057e215a070c02b01bb0cac00040a780560c9204ac0f32905018691a8639014e172485194c90a2202fc04a8344809b10644f54011899600442b6802b01be03749f340118022132c22f8061009a13bc5ab404d89da132c22f801100c22d342758b37163a013426583ef01c2132c22f84eb0022018459b8b4d0cda035c4f58417086a2c741cd83510bb213bc2b183f70ab61dd43bb86a3048e448c4078493096a094c23f829914f5038626580de80c3035c02b40118996117c06b84eb04ce037c030855b0ada0044294843501c211ba06fc26709d60ab415580df00f24efc2e540f388ca2d9a070c4dd09b6299457283c11621037e156807907dd02168758eb480af137c26e89ea8023004401580dc802300ac25781cf088e1fec2b6810909d6035c23e851509da147496f813504661314a0d805701c2021400840dd8a36187206dc289002102562e480710876438400e809508b902fea2683a9289502562eb8529000102461d980170342024400b81a1137a005c0d0937714610246a0d839c802f0ecc00b807f85ca010ca0d82b4802f0244003810f002e136c50c807f092606743858a112806285203fc09100fe0ecc91084db0a220d1c26a80dd141d01fe04884db0a22135450783b300fe14a200bc00701220ecc2e2842f17ce14441a38a250122136c26a8a0f0a3e171404884db09aa283c0d68b4b000e02fca54830d062e01ec21783b317ce043c2768511068e036ca5a87fb0c3a08a41c5887d09d6005c079862101c62d0404a8c91109a48dc08a8cd681b7136c26a8a0f0a3a2892048c0db1f22037c0488bea81bf3e449bd80db0122037c172817c81bf3e441d9944d068e036c04885ad01bb147c20c40db87662acc7c840bf80e201bc06e80db07d101fe376935b1449019e23e946d0c39016e64e905706e2418a028c2e70245005e05985e70865005603380150ada001c86b91af05d2005c0d0830d04ce156c028805b0bee07241d9922109be0b8c04a84e91a01016e02d84df0609016e03f805b099a2a3203fc4cd135d016e0a7828301be2dcc11d84fb1661014600a806700b601444dd40158bca00ac631801480a3019c00385f700b6072486b8949002e099c2b6805113be1eec3e087c30bb6074c8b6877903b201fc5519167154101fe03380070bee016c0e490d71292005c13391af05d21794015854d0b8e186c20b805500fe2ac44f288de80ff029488c405b802e46bc0d082e90bca00ac03f805b017e15342e38c63233e156c06f814f0fa21d3c38890cd1409037e141821b01bd02fe02d807f002e099c8d782e9000e00542ad856d017d037e2ed81d3048a09348b040bf8506086c0a7916116222c04a988b0480b701fc00b8267235e0ba400380bf14ca297c52e86530b72)) (q (ReplayFast.packedGroup 6 0x19cc36b85f1235e13bc02e814702620d4405680c50ab603443f940c5a0ce15740ae40ad89f246bc277814700d619cc36b85f116924214058836d25be008c351942702ba1574007405d89de05c402784f90ce61b5c2f88b49235e4214277805d209602b42ad80c506a24194058836d06d6375401186a30486509c7f140ada0ea4b7c8328351165202b4068d1230fae14ea02ec05d235e03362778a2880bb13bc33986d709f2283c02e855b009e1694035869b0c76130416c835d003d0316594855d1649017632a804f0ce61b5c2f891af09de01745948b5b100221bc056c24514d5017632a87f30f7645b49248b5b16d5013e33986d70be22d2484284ef009e017409789ad131e16cc05687f30f7645b4062873f141d031627c804f0ce613bc02e8b490dae16640979085135a17c44c780ad0fe61eec8b683510f821de431289890b9a16cc89187d70bfe105c06292df207e1e5433686a709964b7450780cd08aa19542968dcb09020a5c4ab40c5825e419c4d594c3081502b62ae89aa80bb013c3398b49210a0174056808d0aba04040ed8996815b056c0ed8998811b10742b1828b0fe501763398b490dae17c44a64051a3f640fa027c673169246bc4ac4041a62a537201cc019015900de31d832503da02ec0524027804e013c18a830b00f600dc01c816d008100e602e859f007223dc16c885503da000201cd2f300724fb42608b5d15de02344018a8e808302642608184806f0004013804f02da01ec185804f004e00dc0a78315014e0b6c02081a702662de42d986b50ff242cc93b8a8e80830e947c8403782522b4426b81a71f22130447b80510131009e090802b0002013c18a830b00f6034410f8681006e069c7b08f7505f6009c00481ed02fe0b642608f90804f13fc08c841108120e149798f8100823e1c7a78cd306e603140f7802714ae0a9c70a8127026e3a3a01bc03702270bec4e240379eea007c01b92e50e61017602e826881a30b14068404f8b9e0c2c0278d4104fa01ec08c868f015a09cc47b404f80020c2c8428315022633ac42a90d9009d048e3ae92d70131044e351820f239e09fa070c0a50a3a00241e240a58a3a1e9a006c30d0019025e09184db0281025636f816880bf029417081828043046c0ab86e50225003600b807b25da497418080e722d6000401082e903be459402f84f7153e0034019855b00b253c40bd815f02e605e42fd809480bf017c180916b24ba45943d384ff03da1a8c16b809701c215fa006c2d700f632a42d2925d22ca05a4087805f001a025c19692890fb6057c02c402182724f8c0ba924f22ca475c0108287068a0b5c006810f02d105d69f18174832b032400b8322815309dc05482a28327286c20c419189820942063c315018d063e26a84d113d50346068809923221d72068c2c525920344a8888f6831b0c2c0734189837650940784187a4364a0c90c41859f224c2c825411985620262082c40d0131029652780a51556041408c8aa30ca6015ca374119814a2aac0828187154e04645528aa3031209e40c28aa1086a1874073855b0b722e3c94f822d06f106160528aab05f6041455185b9030a26e20c4c0a515560bec0828187154e2a8c2dc8653023219ac4a483070bbe453491e880f101a0b6c43787b32816277c06482a10d12156c95189ed262a139a0c3caa5014a2aac94f8aa3020a202c8b692490022135c5504185899e27aa08cc10505c602945558a9d0bba19ac0828aa30ca616e498f40a5814a13bc55040a5814a2a9c27c89ed0936041428084fb153a27ac25881db154a0fe452740a5802a2a9408280a5030a2a82052c4fb153a17dc280841d0892435c4a480a509f204620c2c9eb09de195426e8aab28de293a028d2f3179d011e02392210465011e0238812800f001c0284183800e127205ac007016905fe0038c2e82f7001c5f84179800e096a0bbc007160505ce0038b9482db001ca944167800e07520b0c00708dd057e003925682bb001c5b6415b800e26da0abc00712b9053600389a88297001c5894147800e2dda0a2c007148905060038b56827b001c5164133800e2dea098c007165504be00389ae8253001c56e4123800e2c5a090c00705cd046e00389ce822b001c5264113800e28fa087c00709d104160038aa88203001c4d9407f800e2cda024c04904460f1c16c83af076200961438024809b01fc0264081810232a207fc26306f902de05b80b3183103ce079816f197502e68ed90cb0a51028605c80a081ef4fb49ee852881e734dc0ae8d3481df4fb405c40ed983e05bc0b98c94814702e40514047808e37ec0bc8cbc80ab0154003c0070b5903ae4018a0e8127024c15440e18cea03b205fc75d240623da04ac41d0cc9021e03f8086812303643f0852880ff0254a418b8520ad001e00380bf09c6024407584e313ea038403f89d281c31744070865f215d03ae070865f09c610bc276809113a652044f440bf9086138c2e483a90c7e13ac8fa80bf284a47449ef87e10b95038e07186a11eee119470440e38d42118c2348e0e80c343043a0404f811a272a003c04f0122001c0f8404f81c6013c0038a67009e0182071c4ef0b59018600385c923c2139431c90a3000202fc9ef806081c3001c0ce40db8322235a061c1cf0c3902660a08294810f0fac0264079a18208ca00bc145002d) (ReplayFast.packedGroup 6 0x1fd4276804923e203ec8e882ee81670ba419284eb01be0ab40318049058e040c0a9853701662dc2062c2e90656017e276804927ba017a05fc2e90329012e05a804a8173044c5174099809e026408a40b3a5e64f3c25c405f8656012402681af00bd026617d811a812f17b433a8f9680bf011c8e892dd00f618a2026c05f009a01fe1618006809b147c1958059046e0134544405fa7da147c1959425084226f2026c32b088247440744045800e13ac2768045010a017c17f832b017202cc02687e080bf00ac27584ed064a0cac03c80df012e03da022c147005613ac2768047008a017c1924045808e13ac03f85cb04da033c0158099026a0274022823911ad02661368047020203f40aa807880ff00ac28d807f01990136023801109d613b4257804d258a53da04bc7e123e101fe932814907be235a02fc0bf29be0262026c10d255e2c2a023c4eb09de13b428f851d0a32021402393dd26f654bc9de805f009a437c03f807b0b6e284c2ad809713de0b0c0be4097812e03145ba805702cd03162e8816107a619a4364880f101a1f143d9904719ea0ee4a4e814a80ff011c9de937b010a146428e851f00fe1a8c18d8a1280ff147c28e8519008e4ef49bd847d0099017e02393bd26f6021428c851d0a3e013403d944d06860e445094047835e017c0c185190a3a147c27584ef09da011a02fc0850a32147428f84eb09de13b4038807b01ce470c02390df072221c43918cc5018a11e40b0805700fd011e8e1804705b605d491091b511e60132023c04300b2017c0c980468307490419794aa810b021428f8519008e23cc03d8140810b147428f851926f64ef401580670099019604280ff0306019415c407980f227c4518419d89de0054000409383f2024a0cdc2d90b3e169410f854683330b6418682d683234bcc137418f880205020c5c02f001e0f7a0c2c04f000d02164d3808483071974222417fa7c64a0c92740fba1de4dec1ef402981f600a20b7c39913a20bdc4af40ad9b0e3d2c11f8f56807b17f4056403b807a00ec74e416393fe13ac500415785c6055a079c149019900a6014816f02c603cc8588eda82ef0cc41d193ce82eb2ba402c41738d4642049e2841f195d05167c88ecb0316412a04bc057012d03060a2810e801b17dc006400581820012035c06b00090206040800480bb017400240118022001206fc0df0009029e05380048187030c002406780ce001200ac015000905c6a30800482db0f54002405180a200120b4c4970009057e0e8800481af035c002415d877e00120adc3e3000900ae0158004819717dc065402d805a001205ac5f70169056612f8004829f3294002412d825a00120a6c1590009051e53b8004828b14cc00241418ff6001209dc5f722c504e62fb82c4826b245c00241338a0a0012098d50f000904be0dc8004825352d40024127a892001208cc54d000904162b680048203183400240fd8c0e0012076c5e30009034e2e3800481a310fc00240cf888e0012066c61d000903165d9905e804b0a1401240b1831e05da056c691044d00e60368038809f013c0d5408d81da305a035c02b233d0176133808280a300ac36c404b875e04d2002ca15139600140a2805102be291c357929e800b012c52180050602272c27d84f913c20514028805d21ae26943f68b2080bb133c32a926923961e3c2c4916d0e7d012e0288501009501460668a47254e4ae40a2402380460c9a027c3010009008e00780c880270cac021400f861601ec0098521001e2274179401380f60c2c9728059098208da007c25717c100162779085235e19cc5a484f9000a003c03589a516ca2a0402883ba801f19cc5a49085001e081400284f90dae17c42778041017e432c65a8105029a268c26089ef099e264a007c67300f613e436b85f104b20462002c0230026013c3398b49210a08141dd8013000a0d4433986d70be226fa002c0230ce62d248428205015a004c02e804f09f21b5c2f88599011a001481f8fdb047a090c07382691b95001601186731692421410280ad0026017402784f90dae17c42d2800501624b7c0eb8cb50d46003c31d807b0a9e157414f8a6d05d62ac2046c41d011a15744e381d316a502b6011801300ba013c27c86730dae17c45a491af210a0814056849520923f840e9824314de374c1a880b120c502b60118673169242141028013009e1b5c2f891af018a02b41a88b1a818b008c3398b49210a081402e804f09f21b5c2f885a5235e001405892df03ae32d4351863b00f629e42a7829f05d62af2056cfdb03a6272a028c0fd03c9008e27c8022805f03240138324802713e40098023814a19cc36b85f1169213bc85d80b30245004e011804f09f219cc36b85f116924214017801301ce081465a90cb064a1a54056813b047a0142056c695027608141fa40138ce6017427c86d70be213bc9a0807b004e0a7c06486950276488c0c58012805f1a8c339869b210a017402786d70be22d248d782ad0556081405680e7196a031401780cf01a60a7c11e8fe11fbe14247a740c580e202ca056c63b0be2169484284ef004e153c02c89df0dc601ec87c8b2305d60a7a011c05d009e13e433986d70be216945a4908509de0014058836d25be075c01186a30c76509c65a807b004e153c14f880300b2277c159819080bb42142778a27009e))) (q (q (ReplayFast.packedGroup 6 0x7c016825d0182127a016c0050006007c01680d3021d007e86088d7001b0034002813f02ca0394860800315c606740018307003e043a007c50f01ce1c0404940058006001409f807b011605044794005801e000c01c90c1014213ac008803b000600ac0a085cb017a00140c0403b800603443764039830a00e409b80010006028427f815d016100e686080a10fca02c2007c003001e049c01c800302e100e6001819d0491003e00780b12182028a011c003010a0282007c0450007000c011832b0072003c2e5803b13ba26f4979807f024500ee0018023001e172c99a8038801f00e49bd803927be000c01c832b0046003403d944d1426003c02340398006009e195801300f1008e001851f000609b40268078800700040118003007a00d403c4003804600d40038023004e00f402090c109961a04027800b005e264418482c10d46049401c84ff1916235c07c84110826022419d8751012e02d49b381e70006016c01d83d92a120634a3f8c970e0e47148c08ca1034e04443cf8c488073264425e88690072235a020c03d04de54fc0188590807f002c003403d8046001c161800a8073104424f40238026008c0098039218243bc06d40398026023a01ac00d024100c6087802180421304009899110aa064446b40218982004c018841700260084000802b030a057427f80cd0982001c310800b0cee11d40698129016e053c03584bd0996000c03a8309006a33044a9803782c628bc51386e5138900d603484750d020ecc0f58035199e02347af8f5725e602b404940358766105c13783db25e604ac46b83cd091a48b421440218996061401a82db0042001c012813d054a28ba010c007083a10940d38035004e13040098417005e002c160830901ce143c01081f9006e00f48608109020e00e446b403d876609bc1ed843d251a3dec207834f1f0100de1da89fc806b1304019c01300630bcc86080da805f0bfc005402184c2430403e401f81a604a2009c00d000d003e9e283ea801b0034007800b061a4dec000832b0129003e005830d001a004c000400d80160c34188800f05fe007c976802f001a1a8c01980a5033219dc2d28131038e047c2aa8c6904260f244c88030801b00bc00f800b06222d2c01080310f3a00340f69245033100860058311006a007c1868043097e00bc08780d300422154417817324c50086027800b05fe007c01a84f7219604140ba817902f60b8c010403580160c3400f8043005e003c02784ff006a002c18682ff001e039c138815700b100c606a800c805f002c1868013003f4dec005830d0de1002e00b800b27be01ec07d80250829002e0178323005e005c2a8801705b6007c0058025006213049bb80f1031201948e88053217500c600b802f01f64bcc0128748803f002c00f802f002e0094053921b21de0c8c018818f006e4bcc099810f01e100de5f0920301e200d608c810e80630b6c260818900ca1a64066402f8016005c012802f21de1304063401f8002002e00f832b002e13ac8a9800b005601ec964813925ca040c177400b802e13ac8a9804d06560094018806d035e040c07892f328360ae40058035007a014201ad41b035e01c439687f5029208aa018c01709d6454c00f832b243e474401880fb05dd00c600b91d1065600949bd8476803f0cac02f8017065613ac8a98025003e01b408180f125e60df43b88f74803f005c1958035004a474407d8e4c802f005c1958048802f0124000803f0056007c00b925d22ca032401b819b02da1e14571401f807e00ac0008025003e00c405380f3053d00fe012803f00f6009c8b580f50272042201fc001004a00fc018801724ba45948eb94d5019604ec3c2813f066a07b41e783a7060500fe012801f034e000401f8017019200dc16c819b044a2b8c9dd8060807f00bc14f8149118d00c6a9f831d218205dc21b4025804a013c0b74025804a0ba4018832b009200d603d92e5009a0af2018c02500f60ba4013802f22d60ba49728035140d009610f82e9008200940bf803126f609d45714031817e0b6c01280e1002e010401880010d46156c19c8099009e1c744e382fb147100c60208001017e009400b82e9043e05fc020803705b2015401884c127da27ba018c0bf004a087c1748017006e0b649ef80e10982021a012c041017e026402780010166009427f8009009600c40a3816901a6019c02b810f01c603bc0754031809602fc0208001009e009427f8677001211d4174806301661a0416d8099043e02a431d8285050e0b1c34d8049036e132c63a80770156042c0c3848d022e01a40f98f8300e601b445480af1126027c97987f90ea202341b1880710ce1c340cb80b916fa088429f80b5006200fc44c403198ea4ad437f875f00620d5c2338e0a817316544398c7281570ba421b92f3018901de1748077022e23da054c001009e13fc00482db043e0b64260815101524fb4a128077022e0bba054c21f0152061c19240a980ca4bcc05c404b80820004027802509fe19dc174821f00964ddc16c404b8c76121a012c0b3017e0104000821f05d202a415184110812143405592f30186033c07d804905b2012c01240cf80c60004062c02f118e09bc16385368187029c15680c28173541c0a240b38082013c0d380b8811b05ac260808c80830cac05f84eb018a0ba419280410166) (ReplayFast.packedGroup 3 0x364008863900e204bc34985cb003a11d4003801706120014034806f005e04140f2802b0d02057c1248021001f008c007895280471b2c0d38036803b047447a80310de500460198007002e0c24001800d002a007c05d801101a6035c0ac4011801a01b400184a50066001c00b8309017601c406c812f020a005401592f3013600741b4815b09fe01740088022801b003401a8032801b00cc00280030056003497980270002140406685cb01ba082c71884eb10aa1c1421b80a106120fc439281f900520e7c048814c804f00340028cc2803f1694001801f10c2020200fc013001b09bc002c027001a430447b80050006)) (q (ReplayFast.packedGroup 2 0x14137801f0066003401a92f30d020014001802b002a001c00b802f06120044870809d029a006c06980d702be03b40968159049211d4004953f004201a400740118066001c001800d006a4bcc16d807100da036409780110d26172c00e809b021e02c400c811701fd00769798033001a00d4001801500da) (q (ReplayFast.packedGroup 1 0x240c5802b01f613040789425019a131429b4009810600240028103028601342e54009800e0014001802b004a0f7c07880df0399001601f8033061a) (ReplayFast.packedGroup 0 0xe004c00480010006001400582cd05d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30695 : (runProg 6 (evenMask 217) (s30695,get4 s30695 0) p30695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h22 h26 h64 h78 h86 h90 h91 h96 h106 h109 h111 h114 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s30695 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,(R (R Z7684 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u68 Z1002 68),(R (R Z5366 u26 26) u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2007,Z6334,Z2007,Z2007⟩,⟨(R Z2881 u64 64),Z7070,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4324 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1235,(R Z5477 u91 91),Z1235,Z1235⟩,⟨(R Z2215 u47 47),(R (R Z6730 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3052,Z7193,Z3052,Z3052⟩⟩,⟨⟨(R Z464 u26 26),Z4608,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u96 Z1583 96),Z5688,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2454,Z6844,Z2454,Z2454⟩,⟨Z3428,Z7349,Z3428,Z3428⟩⟩,⟨⟨(R u14 Z678 14),Z5232,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u4 Z1837 4),Z5866,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2716 u114 114),Z6937,(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3692,(R (R Z7473 u64 64) u128 128),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4196 u91 91),Z7746,(R u65 Z32 65)⟩,⟨(R u117 Z1065 117),(R (R Z5388 u26 26) u90 90),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2044,Z6450,Z2044,Z2044⟩,⟨(R u57 Z2914 57),Z7108,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4366 u91 91),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1394,Z5525,Z1394,Z1394⟩,⟨Z2266,Z6754,Z2266,Z2266⟩,⟨Z3102,Z7229,Z3102,Z3102⟩⟩,⟨⟨Z546,(R Z4676 u114 114),Z546,Z546⟩,⟨(R (R u96 Z1655 96) u128 128),Z5721,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2491,Z6865,Z2491,Z2491⟩,⟨Z3530,Z7377,Z3530,Z3530⟩⟩,⟨⟨Z758,(R Z5276 u106 106),Z758,Z758⟩,⟨(R u53 Z1883 53),(R (R Z6026 u64 64) u128 128),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2742 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3730,Z7512,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4260 u26 26) u90 90),Z7785,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1137,(R (R Z5411 u26 26) u90 90),Z1137,Z1137⟩,⟨Z2071,Z6581,Z2071,Z2071⟩,⟨(R u121 Z2938 121),Z7137,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4496,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1475,Z5552,Z1475,Z1475⟩,⟨(R u111 (R u109 Z2325 109) 111),Z6781,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7277 u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4728,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1736,(R Z5773 u106 106),Z1736,Z1736⟩,⟨Z2623,Z6894,Z2623,Z2623⟩,⟨Z3582,Z7411,Z3582,Z3582⟩⟩,⟨⟨(R Z888 u26 26),(R (R (R (R Z5317 u26 26) u90 90) u91 91) u106 106),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1947,Z6150,Z1947,Z1947⟩,⟨(R u53 (R u22 Z2762 22) 53),(R (R Z7008 u64 64) u128 128),(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩,⟨Z3791,Z7580,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4293 u26 26) u90 90),Z7823,(R u68 Z162 68)⟩,⟨Z1176,(R Z5449 u91 91),Z1176,Z1176⟩,⟨Z2140,Z6682,Z2140,Z2140⟩,⟨(R u57 Z3001 57),Z7173,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z384,(R Z4556 u106 106),Z384,Z384⟩,⟨(R u14 Z1510 14),Z5658,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u109 Z2376 109),Z6810,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3335,Z7303,Z3335,Z3335⟩⟩,⟨⟨(R u14 Z658 14),(R Z5208 u91 91),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1805,Z5801,Z1805,Z1805⟩,⟨Z2670,(R (R Z6916 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3644,(R (R Z7443 u64 64) u128 128),Z3644,Z3644⟩⟩,⟨⟨Z966,(R (R Z5336 u26 26) u90 90),Z966,Z966⟩,⟨Z1971,Z6254,Z1971,Z1971⟩,⟨(R u53 Z2822 53),Z7044,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3833,(R (R Z7626 u64 64) u128 128),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,Z7706,(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),(R (R Z5370 u26 26) u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u111 Z2012 111),Z6366,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2892,Z7074,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4330 u91 91) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5489 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u111 Z2222 111),Z6735,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R Z3074 u64 64),Z7197,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4617,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u96 Z1633 96),(R Z5695 u114 114),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2472,Z6850,Z2472,Z2472⟩,⟨Z3456,Z7358,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z710 15),Z5251,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1853 68),Z5966,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),Z6942,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3712,Z7479,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4217,Z7755,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u22 Z1077 22),(R (R Z5399 u26 26) u90 90),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2053,Z6466,Z2053,Z2053⟩,⟨(R u57 Z2919 57),Z7118,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z317,Z4386,Z317,Z317⟩,⟨(R (R Z1420 u26 26) u32 32),Z5530,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2276,Z6764,Z2276,Z2276⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7247 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4686 u114 114),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1659,Z5734,Z1659,Z1659⟩,⟨(R Z2506 u128 128),(R (R Z6873 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3538,Z7384,Z3538,Z3538⟩⟩,⟨⟨(R u15 Z765 15),Z5283,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6042,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2748 117),Z6976,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3761,Z7533,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R Z4270 u26 26) u90 90),(R (R Z7790 u64 64) u128 128),(R u4 Z148 4)⟩,⟨Z1153,(R (R Z5415 u26 26) u90 90),Z1153,Z1153⟩,⟨Z2077,(R (R Z6626 u64 64) u128 128),Z2077,Z2077⟩,⟨(R (R u121 Z2945 121) u125 125),Z7143,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u4 Z352 4),Z4512,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1481,(R Z5566 u114 114),Z1481,Z1481⟩,⟨(R (R u109 Z2346 109) u125 125),Z6785,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7286 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5194 u26 26) u90 90),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5779 u106 106),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2639,Z6901,Z2639,Z2639⟩,⟨Z3591,Z7417,Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z5322 u26 26) u90 90) u91 91),(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨Z1954,Z6170,Z1954,Z1954⟩,⟨(R u117 Z2787 117),Z7017,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3803,Z7593,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4298 u26 26) u90 90),Z7835,(R u68 Z166 68)⟩,⟨Z1180,(R Z5455 u91 91),Z1180,Z1180⟩,⟨Z2154,(R (R Z6697 u64 64) u128 128),Z2154,Z2154⟩,⟨(R u57 Z3011 57),Z7178,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4572 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,(R Z5665 u106 106),Z1553,Z1553⟩,⟨(R (R Z2400 u78 78) u106 106),Z6823,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3351,Z7321,Z3351,Z3351⟩⟩,⟨⟨(R u14 Z662 14),(R Z5215 u91 91),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1815,(R Z5838 u114 114),Z1815,Z1815⟩,⟨Z2681,Z6921,Z2681,Z2681⟩,⟨Z3672,(R (R Z7452 u64 64) u128 128),Z3672,Z3672⟩⟩,⟨⟨Z970,(R (R Z5352 u26 26) u90 90),Z970,Z970⟩,⟨Z1975,Z6278,Z1975,Z1975⟩,⟨(R u117 Z2836 117),Z7055,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3840,(R (R Z7642 u64 64) u128 128),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,Z7733,(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),(R (R (R (R Z5376 u26 26) u90 90) u106 106) u114 114),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u111 Z2021 111),Z6402,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2901,Z7078,Z2901,Z2901⟩⟩,⟨⟨Z228,(R (R Z4348 u91 91) u114 114),Z228,Z228⟩,⟨Z1347,(R (R Z5496 u91 91) u114 114),Z1347,Z1347⟩,⟨Z2239,Z6739,Z2239,Z2239⟩,⟨Z3088,Z7202,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z512 15),Z4656,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 Z1638 96),Z5700,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6855 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3465,Z7363,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z717 15),Z5264,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u68 Z1860 68),Z5986,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2728 53),Z6950,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3719,(R (R Z7485 u64 64) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4244,(R (R Z7765 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u22 Z1090 22),(R (R (R Z5403 u26 26) u90 90) u114 114),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2061,Z6487,Z2061,Z2061⟩,⟨(R u57 Z2928 57),Z7124,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z330,Z4416,Z330,Z330⟩,⟨Z1447,(R Z5536 u114 114),Z1447,Z1447⟩,⟨(R Z2289 u106 106),Z6769,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3180 u64 64),(R (R Z7256 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4700,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1694 65),Z5745,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6883 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3543,(R (R Z7394 u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5297,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z6098 u64 64) u128 128),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2754 53),Z6994,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3776,(R (R Z7560 u64 64) u128 128),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4280 u26 26) u90 90),(R (R Z7802 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1158,(R Z5424 u91 91),Z1158,Z1158⟩,⟨Z2081,Z6646,Z2081,Z2081⟩,⟨(R u57 Z2949 57),Z7154,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4529 u114 114),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1495 u125 125),Z5571,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u14 Z2361 14),Z6789,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R Z3237 u47 47),Z7295,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z5199 u26 26) u90 90),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1782,(R Z5784 u106 106),Z1782,Z1782⟩,⟨Z2648,Z6907,Z2648,Z2648⟩,⟨Z3596,Z7423,Z3596,Z3596⟩⟩,⟨⟨Z930,(R (R (R Z5326 u26 26) u90 90) u91 91),Z930,Z930⟩,⟨Z1963,Z6210,Z1963,Z1963⟩,⟨(R u53 Z2808 53),Z7027,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3823,Z7601,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4305 u26 26) u90 90),(R (R Z7845 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u22 Z1186 22),(R Z5461 u91 91),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2161,Z6716,Z2161,Z2161⟩,⟨(R u57 Z3015 57),Z7183,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4581 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u15 Z1567 15),(R Z5669 u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u111 Z2432 111),Z6830,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3357,Z7334,Z3357,Z3357⟩⟩,⟨⟨(R u14 Z666 14),(R Z5220 u91 91),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u4 Z1822 4),Z5843,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2699,Z6926,Z2699,Z2699⟩,⟨Z3680,Z7457,Z3680,Z3680⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5357 u26 26) u90 90) u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1981,Z6298,Z1981,Z1981⟩,⟨(R u117 Z2846 117),Z7059,(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3860,(R (R Z7659 u64 64) u128 128),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3970,Z7739,(R u65 Z28 65)⟩,⟨(R u53 (R u22 Z1032 22) 53),(R (R (R Z5381 u26 26) u90 90) u106 106),(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨Z2032,Z6430,Z2032,Z2032⟩,⟨Z2908,(R (R Z7094 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R Z277 u86 86),(R Z4358 u91 91),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1358,(R Z5504 u91 91),Z1358,Z1358⟩,⟨Z2247,Z6746,Z2247,Z2247⟩,⟨Z3098,Z7222,Z3098,Z3098⟩⟩,⟨⟨(R Z541 u79 79),Z4667,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1646 96),(R Z5710 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u111 Z2484 111),Z6861,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3495,Z7368,Z3495,Z3495⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z5272 u106 106),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1871,Z6006,Z1871,Z1871⟩,⟨(R u117 Z2737 117),Z6964,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3725,Z7492,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4254 u26 26) u90 90) u91 91),Z7772,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1129,(R (R (R Z5407 u26 26) u90 90) u114 114),Z1129,Z1129⟩,⟨Z2066,(R (R Z6530 u64 64) u128 128),Z2066,Z2066⟩,⟨(R u121 Z2933 121),Z7132,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4480,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1471,(R Z5542 u106 106),Z1471,Z1471⟩,⟨Z2293,Z6775,Z2293,Z2293⟩,⟨Z3203,Z7263,Z3203,Z3203⟩⟩,⟨⟨(R u68 Z577 68),Z4713,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1712,(R (R Z5768 u106 106) u114 114),Z1712,Z1712⟩,⟨Z2582,Z6888,Z2582,Z2582⟩,⟨Z3574,Z7400,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z849 65),Z5309,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1939,Z6126,Z1939,Z1939⟩,⟨(R u53 Z2758 53),Z7003,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3784,Z7574,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4289 u26 26) u90 90) u114 114),(R (R Z7814 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1165,(R Z5443 u91 91),Z1165,Z1165⟩,⟨(R u121 Z2125 121),Z6666,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2973 121),Z7163,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4548,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1499 u125 125),Z5583,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2365,Z6798,Z2365,Z2365⟩,⟨Z3317,Z7299,Z3317,Z3317⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z5204 u26 26) u90 90),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1797,(R Z5796 u114 114),Z1797,Z1797⟩,⟨Z2665,Z6911,Z2665,Z2665⟩,⟨Z3633,Z7430,Z3633,Z3633⟩⟩,⟨⟨Z947,(R (R Z5331 u26 26) u90 90),Z947,Z947⟩,⟨Z1967,(R (R Z6230 u64 64) u128 128),Z1967,Z1967⟩,⟨(R u53 Z2818 53),Z7037,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3829,Z7613,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4310 u26 26) u90 90),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1217 96),(R (R Z5469 u91 91) u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2198,Z6722,Z2198,Z2198⟩,⟨(R u121 Z3036 121),Z7189,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z436,(R Z4586 u106 106),Z436,Z436⟩,⟨Z1571,Z5675,Z1571,Z1571⟩,⟨(R u111 (R u109 Z2439 109) 111),(R (R Z6838 u64 64) u128 128),(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨Z3417,(R (R Z7342 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u14 Z670 14),Z5226,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u4 Z1831 4),Z5849,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2710,Z6933,Z2710,Z2710⟩,⟨Z3686,Z7464,Z3686,Z3686⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z5361 u26 26) u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2001 u47 47),Z6318,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2865,Z7066,Z2865,Z2865⟩,⟨Z3873,(R (R Z7672 u64 64) u128 128),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3878,Z7688,(R u1 Z7 1)⟩,⟨(R u68 Z1004 68),(R (R (R Z5367 u26 26) u90 90) u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u111 Z2008 111),Z6342,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2882,Z7071,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z208 65),(R Z4326 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1248 57),(R Z5478 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2216 111),Z6732,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3068,Z7194,Z3068,Z3068⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4610,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u96 Z1588 96),Z5691,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2465,Z6846,Z2465,Z2465⟩,⟨Z3430,(R (R Z7352 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R u15 Z706 15),Z5233,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1838 4),Z5954,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2717,Z6938,Z2717,Z2717⟩,⟨Z3696,Z7474,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4200,(R (R Z7747 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R (R Z5389 u26 26) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2045,Z6454,Z2045,Z2045⟩,⟨(R u57 Z2916 57),Z7109,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z295 15),(R Z4368 u91 91),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5526 u114 114),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2267,Z6755,Z2267,Z2267⟩,⟨(R Z3103 u128 128),(R (R Z7237 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4678 u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5723,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2493,(R (R Z6868 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3531,Z7379,Z3531,Z3531⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z5278,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u53 Z1887 53),Z6030,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2744 117),Z6972,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3756,Z7522,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4265 u26 26) u90 90),(R (R Z7786 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1146,(R (R Z5412 u26 26) u90 90),Z1146,Z1146⟩,⟨Z2072,Z6585,Z2072,Z2072⟩,⟨(R u121 Z2942 121),Z7139,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4500,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1476,(R Z5553 u114 114),Z1476,Z1476⟩,⟨(R u109 Z2328 109),Z6782,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7279,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4729,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1760 u106 106),(R (R Z5774 u106 106) u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2634,Z6896,Z2634,Z2634⟩,⟨Z3585,Z7412,Z3585,Z3585⟩⟩,⟨⟨(R (R Z913 u86 86) u114 114),(R (R (R Z5318 u26 26) u90 90) u91 91),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨Z1948,Z6154,Z1948,Z1948⟩,⟨(R u53 (R u22 Z2763 22) 53),Z7012,(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩,⟨Z3792,Z7586,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4294 u26 26) u90 90),(R (R Z7826 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1177,(R Z5451 u91 91),Z1177,Z1177⟩,⟨Z2147,(R (R Z6685 u64 64) u128 128),Z2147,Z2147⟩,⟨(R u57 Z3002 57),Z7175,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z387,(R Z4562 u106 106),Z387,Z387⟩,⟨(R u22 (R u14 Z1520 14) 22),Z5660,(R u22 (R u14 Z1520 14) 22),(R u22 (R u14 Z1520 14) 22)⟩,⟨(R u109 Z2377 109),Z6819,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3337,(R (R Z7306 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u14 Z659 14),(R Z5210 u91 91),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1808,(R Z5802 u114 114),Z1808,Z1808⟩,⟨Z2671,Z6917,Z2671,Z2671⟩,⟨Z3647,Z7444,Z3647,Z3647⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z5337 u26 26) u90 90),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1972,Z6266,Z1972,Z1972⟩,⟨(R u117 Z2833 117),Z7048,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3835,(R (R Z7629 u64 64) u128 128),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R (R Z7722 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),(R (R Z5371 u26 26) u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u111 Z2014 111),Z6374,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2895,Z7075,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4332 u91 91) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1342,(R Z5490 u91 91),Z1342,Z1342⟩,⟨(R u111 Z2228 111),Z6736,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R Z3075 u64 64),Z7198,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z493,Z4620,Z493,Z493⟩,⟨(R u96 Z1634 96),(R Z5697 u114 114),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6851,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3458,Z7360,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z711 15),(R Z5252 u114 114),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u68 Z1854 68),Z5970,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2724 53),Z6944,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3713,Z7481,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4220,(R (R Z7758 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u22 Z1082 22),(R (R Z5400 u26 26) u90 90),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2055,Z6470,Z2055,Z2055⟩,⟨(R u57 Z2921 57),Z7119,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z323,(R Z4399 u114 114),Z323,Z323⟩,⟨(R u96 Z1438 96),Z5531,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2278,Z6766,Z2278,Z2278⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7248,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4688 u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u1 Z1663 1),Z5736,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6874,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3539,(R (R Z7387 u64 64) u128 128),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z767 15),(R Z5292 u114 114),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u117 Z1907 117),Z6054,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2751 117),Z6978,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3762,Z7537,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R (R Z4273 u26 26) u90 90) u106 106),(R (R Z7793 u64 64) u128 128),(R u4 Z149 4)⟩,⟨Z1154,(R (R Z5416 u26 26) u90 90),Z1154,Z1154⟩,⟨Z2078,Z6630,Z2078,Z2078⟩,⟨Z2946,(R (R Z7144 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z353 4),(R Z4516 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1484,Z5567,Z1484,Z1484⟩,⟨Z2348,Z6786,Z2348,Z2348⟩,⟨(R Z3233 u64 64),(R (R Z7289 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z595,(R (R Z5196 u26 26) u90 90),Z595,Z595⟩,⟨Z1765,(R Z5780 u106 106),Z1765,Z1765⟩,⟨Z2645,Z6902,Z2645,Z2645⟩,⟨Z3593,Z7418,Z3593,Z3593⟩⟩,⟨⟨Z917,(R (R (R Z5323 u26 26) u90 90) u91 91),Z917,Z917⟩,⟨Z1957,Z6174,Z1957,Z1957⟩,⟨(R (R Z2805 u86 86) u114 114),(R (R Z7021 u64 64) u128 128),(R (R Z2805 u86 86) u114 114),(R (R Z2805 u86 86) u114 114)⟩,⟨Z3806,(R (R Z7596 u64 64) u128 128),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4301 u26 26) u90 90),(R (R Z7836 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1181,(R Z5457 u91 91),Z1181,Z1181⟩,⟨Z2157,(R (R Z6698 u64 64) u128 128),Z2157,Z2157⟩,⟨(R u57 Z3012 57),Z7179,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4576 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1564,(R (R Z5666 u106 106) u114 114),Z1564,Z1564⟩,⟨(R u111 (R u109 Z2428 109) 111),Z6825,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨Z3352,Z7323,Z3352,Z3352⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z5216 u91 91) u114 114),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1816,(R Z5839 u114 114),Z1816,Z1816⟩,⟨Z2692,Z6923,Z2692,Z2692⟩,⟨Z3674,Z7453,Z3674,Z3674⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5353 u26 26) u90 90) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1976,Z6286,Z1976,Z1976⟩,⟨(R u117 Z2843 117),Z7056,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3854,Z7643,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,Z7735,(R u65 Z25 65)⟩,⟨Z1018,(R (R (R Z5377 u26 26) u90 90) u106 106),Z1018,Z1018⟩,⟨(R u111 Z2023 111),Z6406,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z2904,Z7080,Z2904,Z2904⟩⟩,⟨⟨(R u14 Z243 14),(R Z4350 u91 91),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1349,(R (R Z5497 u91 91) u114 114),Z1349,Z1349⟩,⟨Z2242,Z6742,Z2242,Z2242⟩,⟨Z3092,Z7205,Z3092,Z3092⟩⟩,⟨⟨Z517,Z4660,Z517,Z517⟩,⟨(R u96 Z1640 96),Z5705,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2480 u64 64),Z6857,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3467,Z7364,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z719 15),(R Z5268 u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u68 Z1862 68),Z5990,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2732 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3721,(R (R Z7488 u64 64) u128 128),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4245,(R (R Z7768 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u22 Z1093 22),(R (R (R Z5404 u26 26) u90 90) u114 114),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2062,(R (R Z6490 u64 64) u128 128),Z2062,Z2062⟩,⟨(R u57 Z2929 57),(R (R Z7127 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z332 u79 79),Z4418,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1450,Z5538,Z1450,Z1450⟩,⟨(R Z2290 u106 106),Z6770,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3181 u64 64),Z7259,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4704,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1698 65),(R Z5754 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6884,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3547,(R (R Z7397 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z814 1),(R Z5301 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,Z6106,Z1924,Z1924⟩,⟨(R u53 Z2755 53),Z6997,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3778,(R (R Z7563 u64 64) u128 128),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4285 u26 26) u90 90),Z7804,(R u4 Z154 4)⟩,⟨Z1160,(R (R Z5425 u91 91) u114 114),Z1160,Z1160⟩,⟨Z2082,(R (R Z6650 u64 64) u128 128),Z2082,Z2082⟩,⟨(R u57 Z2951 57),(R (R Z7157 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4532 u114 114),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1496 u125 125),(R Z5573 u114 114),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2362,(R (R Z6792 u64 64) u128 128),Z2362,Z2362⟩,⟨(R u111 Z3256 111),Z7296,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u109 Z645 109),(R (R Z5201 u26 26) u90 90),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1787,(R Z5785 u106 106),Z1787,Z1787⟩,⟨Z2649,Z6908,Z2649,Z2649⟩,⟨Z3613,Z7425,Z3613,Z3613⟩⟩,⟨⟨Z935,(R (R Z5328 u26 26) u90 90),Z935,Z935⟩,⟨Z1964,Z6214,Z1964,Z1964⟩,⟨(R u53 Z2809 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3826,Z7603,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4306 u26 26) u90 90),(R (R Z7848 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R Z1207 u32 32),(R Z5462 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2162,Z6718,Z2162,Z2162⟩,⟨(R u121 Z3026 121),Z7184,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4582 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1568,(R Z5670 u106 106),Z1568,Z1568⟩,⟨(R u111 Z2433 111),Z6831,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3359,Z7336,Z3359,Z3359⟩⟩,⟨⟨(R u14 Z667 14),Z5223,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u4 Z1825 4),Z5845,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2700,Z6927,Z2700,Z2700⟩,⟨Z3682,Z7459,Z3682,Z3682⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5358 u26 26) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1984,Z6302,Z1984,Z1984⟩,⟨(R u117 Z2847 117),Z7062,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3861,Z7661,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4190 u26 26) u90 90),(R (R Z7740 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),(R (R Z5383 u26 26) u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2033,Z6434,Z2033,Z2033⟩,⟨(R Z2909 u128 128),Z7095,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4360 u91 91),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1363,(R Z5506 u91 91),Z1363,Z1363⟩,⟨Z2248,(R (R Z6747 u64 64) u128 128),Z2248,Z2248⟩,⟨(R Z3099 u128 128),Z7225,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z543 u91 91),Z4668,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1649 96),(R Z5713 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u111 Z2485 111),(R (R Z6862 u64 64) u128 128),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3498,(R (R Z7369 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z5273 u106 106),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u53 Z1874 53),Z6010,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2738 117),Z6965,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3726,(R (R Z7500 u64 64) u128 128),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4256 u26 26) u90 90) u91 91),(R (R Z7775 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1132,(R (R Z5408 u26 26) u90 90),Z1132,Z1132⟩,⟨Z2067,Z6534,Z2067,Z2067⟩,⟨(R u121 Z2934 121),Z7133,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4488,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1472,(R Z5544 u106 106),Z1472,Z1472⟩,⟨(R Z2294 u106 106),Z6777,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3204,(R (R Z7264 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u68 Z580 68),Z4716,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1726,(R Z5769 u106 106),Z1726,Z1726⟩,⟨Z2583,Z6889,Z2583,Z2583⟩,⟨Z3575,Z7402,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5313 u26 26) u90 90) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1942,Z6130,Z1942,Z1942⟩,⟨(R u53 Z2759 53),Z7004,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3786,(R (R Z7577 u64 64) u128 128),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R (R Z4290 u26 26) u90 90) u114 114),(R (R Z7817 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1166,(R (R Z5444 u91 91) u106 106),Z1166,Z1166⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z6669 u64 64) u128 128),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R (R Z2998 u90 90) u106 106) u114 114),(R (R Z7166 u64 64) u128 128),(R (R (R Z2998 u90 90) u106 106) u114 114),(R (R (R Z2998 u90 90) u106 106) u114 114)⟩⟩,⟨⟨(R u68 Z377 68),Z4552,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1500,Z5584,Z1500,Z1500⟩,⟨(R u14 Z2366 14),(R (R Z6805 u64 64) u128 128),(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3325,Z7300,Z3325,Z3325⟩⟩,⟨⟨(R u14 Z655 14),(R (R Z5205 u26 26) u90 90),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1799,Z5797,Z1799,Z1799⟩,⟨Z2666,Z6912,Z2666,Z2666⟩,⟨Z3637,(R (R Z7433 u64 64) u128 128),Z3637,Z3637⟩⟩,⟨⟨Z950,(R (R Z5333 u26 26) u90 90),Z950,Z950⟩,⟨Z1968,Z6234,Z1968,Z1968⟩,⟨(R u53 Z2819 53),Z7038,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3830,(R (R Z7617 u64 64) u128 128),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4312 u26 26) u90 90),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1226 96),(R (R Z5471 u91 91) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2210 u47 47),Z6725,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3037 121),Z7190,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z440,(R Z4588 u106 106),Z440,Z440⟩,⟨(R u15 Z1572 15),Z5677,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z6839,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨Z3418,Z7343,Z3418,Z3418⟩⟩,⟨⟨(R u14 Z671 14),Z5228,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u4 Z1833 4),Z5852,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2713 u114 114),Z6934,(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3688,(R (R Z7467 u64 64) u128 128),Z3688,Z3688⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z5362 u26 26) u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2002 u47 47),Z6322,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2875,(R (R Z7067 u64 64) u128 128),Z2875,Z2875⟩,⟨Z3874,Z7674,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R (R Z7696 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u68 Z1006 68),(R (R Z5368 u26 26) u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2010,(R (R Z6346 u64 64) u128 128),Z2010,Z2010⟩,⟨(R Z2883 u64 64),Z7072,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4328 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1279 121),(R Z5479 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2220 111),Z6733,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3072,Z7195,Z3072,Z3072⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4613,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1594,(R Z5693 u114 114),Z1594,Z1594⟩,⟨Z2467,(R (R Z6847 u64 64) u128 128),Z2467,Z2467⟩,⟨Z3451,Z7353,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z707 15),Z5234,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u68 Z1848 68),Z5958,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2718 u114 114),Z6940,(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3707,Z7475,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4213 u106 106),Z7750,(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z5397 u26 26) u90 90) u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2050,Z6458,Z2050,Z2050⟩,⟨(R u57 Z2917 57),Z7114,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z301 15),Z4378,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1418 u26 26),Z5528,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2268,Z6759,Z2268,Z2268⟩,⟨(R Z3104 u128 128),Z7238,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4679 u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5732 u114 114),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2495,Z6869,Z2495,Z2495⟩,⟨Z3533,(R (R Z7382 u64 64) u128 128),Z3533,Z3533⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z5281,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u117 Z1900 117),Z6034,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2745 117),Z6973,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3758,(R (R Z7530 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4266 u26 26) u90 90),Z7787,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1151,(R (R Z5413 u26 26) u90 90),Z1151,Z1151⟩,⟨Z2073,(R (R Z6598 u64 64) u128 128),Z2073,Z2073⟩,⟨(R u121 Z2943 121),Z7140,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4504,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1478,Z5556,Z1478,Z1478⟩,⟨(R u111 (R u109 Z2334 109) 111),Z6783,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨(R Z3209 u125 125),(R (R Z7282 u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u68 Z589 68),Z4732,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5775 u106 106) u114 114),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2635,Z6897,Z2635,Z2635⟩,⟨Z3586,Z7414,Z3586,Z3586⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R (R Z5320 u26 26) u90 90) u91 91),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1949,Z6162,Z1949,Z1949⟩,⟨(R u117 Z2781 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3799,(R (R Z7587 u64 64) u128 128),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4296 u26 26) u90 90),(R (R Z7829 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1178,(R Z5452 u91 91),Z1178,Z1178⟩,⟨Z2149,(R (R Z6686 u64 64) u128 128),Z2149,Z2149⟩,⟨(R u57 Z3003 57),Z7176,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4564 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1530 96),Z5661,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u109 Z2382 109),Z6820,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3339,Z7311,Z3339,Z3339⟩⟩,⟨⟨(R u14 Z660 14),(R (R Z5212 u91 91) u106 106),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1813,Z5807,Z1813,Z1813⟩,⟨Z2675,Z6919,Z2675,Z2675⟩,⟨Z3651,Z7447,Z3651,Z3651⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z5338 u26 26) u90 90),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1973,Z6270,Z1973,Z1973⟩,⟨(R u117 Z2834 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3837,(R (R Z7632 u64 64) u128 128),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R (R Z7726 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z5373 u26 26) u90 90) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u111 Z2018 111),Z6394,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2897,Z7076,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z219 65),(R Z4334 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1343,(R Z5492 u91 91),Z1343,Z1343⟩,⟨(R u111 Z2233 111),Z6737,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3086,Z7200,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z500 15),(R Z4650 u114 114),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u96 Z1635 96),Z5698,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6852,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3460,(R (R Z7361 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z713 15),Z5256,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u68 Z1857 68),Z5974,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2725 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3716,(R (R Z7482 u64 64) u128 128),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4228,Z7759,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u22 Z1087 22),(R (R Z5401 u26 26) u90 90),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2056,Z6474,Z2056,Z2056⟩,⟨(R u57 Z2922 57),Z7122,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z328 u79 79),Z4402,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1439 96),(R Z5532 u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2285,Z6767,Z2285,Z2285⟩,⟨Z3158,Z7250,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z560 4),Z4696,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1689 65),(R Z5740 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6877 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3540,Z7388,Z3540,Z3540⟩⟩,⟨⟨(R u96 Z803 96),Z5293,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6078,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z6981 u64 64) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3763,(R (R Z7538 u64 64) u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R (R Z4274 u26 26) u90 90) u106 106),(R (R Z7796 u64 64) u128 128),(R u4 Z150 4)⟩,⟨Z1155,(R (R Z5417 u26 26) u90 90),Z1155,Z1155⟩,⟨Z2079,Z6634,Z2079,Z2079⟩,⟨(R u57 Z2947 57),Z7148,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4520,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1485,Z5568,Z1485,Z1485⟩,⟨Z2359,Z6787,Z2359,Z2359⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7292 u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z599,(R (R Z5197 u26 26) u90 90),Z599,Z599⟩,⟨Z1773,(R Z5781 u106 106),Z1773,Z1773⟩,⟨Z2646,Z6905,Z2646,Z2646⟩,⟨Z3594,Z7419,Z3594,Z3594⟩⟩,⟨⟨Z924,(R (R (R Z5324 u26 26) u90 90) u91 91),Z924,Z924⟩,⟨Z1959,Z6186,Z1959,Z1959⟩,⟨Z2806,Z7023,Z2806,Z2806⟩,⟨Z3808,Z7597,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4302 u26 26) u90 90),(R (R Z7839 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1182,(R (R Z5458 u91 91) u114 114),Z1182,Z1182⟩,⟨Z2158,(R (R Z6710 u64 64) u128 128),Z2158,Z2158⟩,⟨(R u57 Z3013 57),Z7180,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4578 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u15 Z1565 15),(R Z5667 u106 106),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u111 (R u109 Z2429 109) 111),(R (R Z6828 u64 64) u128 128),(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨Z3353,(R (R Z7331 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u14 Z664 14),(R Z5217 u91 91),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1817,(R Z5841 u114 114),Z1817,Z1817⟩,⟨Z2697,Z6924,Z2697,Z2697⟩,⟨Z3675,Z7455,Z3675,Z3675⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5354 u26 26) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1977,(R (R Z6290 u64 64) u128 128),Z1977,Z1977⟩,⟨(R u117 Z2844 117),Z7057,(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3858,(R (R Z7651 u64 64) u128 128),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3914 u91 91),Z7736,(R u65 Z26 65)⟩,⟨Z1023,(R (R (R Z5378 u26 26) u90 90) u106 106),Z1023,Z1023⟩,⟨Z2026,Z6418,Z2026,Z2026⟩,⟨(R Z2906 u128 128),(R (R Z7081 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u22 (R u14 Z248 14) 22),(R Z4352 u91 91),(R u22 (R u14 Z248 14) 22),(R u22 (R u14 Z248 14) 22)⟩,⟨Z1352,(R Z5500 u91 91),Z1352,Z1352⟩,⟨Z2243,Z6743,Z2243,Z2243⟩,⟨Z3093,Z7217,Z3093,Z3093⟩⟩,⟨⟨Z523,Z4665,Z523,Z523⟩,⟨(R u96 Z1643 96),Z5706,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u111 Z2481 111),Z6858,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3488,Z7365,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z722 15),(R Z5270 u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u68 Z1863 68),Z5994,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2735 53),Z6961,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3722,Z7490,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4248,Z7770,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u22 Z1100 22),(R (R (R Z5405 u26 26) u90 90) u114 114),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2064,Z6498,Z2064,Z2064⟩,⟨(R u121 Z2930 121),Z7128,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z333 u79 79),Z4472,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1469,Z5539,Z1469,Z1469⟩,⟨(R Z2291 u106 106),Z6773,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3182 u64 64),Z7260,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4708,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1700 65),(R Z5757 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,Z6885,Z2576,Z2576⟩,⟨Z3548,Z7398,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z840 65),Z5303,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1935,Z6110,Z1935,Z1935⟩,⟨(R u53 Z2756 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3780,(R (R Z7566 u64 64) u128 128),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4286 u26 26) u90 90),(R (R Z7807 u64 64) u128 128),(R u4 Z156 4)⟩,⟨Z1161,(R Z5429 u91 91),Z1161,Z1161⟩,⟨(R u57 Z2086 57),Z6654,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2952 57),Z7159,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4542,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1497 u125 125),(R Z5575 u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u14 Z2363 14),Z6793,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R u111 Z3257 111),Z7297,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z5202 u26 26) u90 90) u114 114),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1788,(R Z5786 u106 106),Z1788,Z1788⟩,⟨Z2660,Z6909,Z2660,Z2660⟩,⟨Z3620,Z7428,Z3620,Z3620⟩⟩,⟨⟨Z940,(R (R Z5329 u26 26) u90 90),Z940,Z940⟩,⟨Z1965,Z6218,Z1965,Z1965⟩,⟨(R u53 Z2810 53),(R (R Z7033 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3827,(R (R Z7604 u64 64) u128 128),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4308 u26 26) u90 90),(R (R Z7851 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u96 Z1213 96),(R (R Z5466 u91 91) u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2189,Z6719,Z2189,Z2189⟩,⟨(R u121 Z3027 121),Z7186,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4584 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u15 Z1569 15),(R Z5671 u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u111 Z2435 111),Z6833,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3382,Z7337,Z3382,Z3382⟩⟩,⟨⟨(R u14 Z668 14),Z5224,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u4 Z1827 4),Z5846,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2701,Z6928,Z2701,Z2701⟩,⟨Z3683,(R (R Z7460 u64 64) u128 128),Z3683,Z3683⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5359 u26 26) u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1990,Z6306,Z1990,Z1990⟩,⟨(R u117 Z2848 117),Z7063,(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3866,Z7663,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4193 u91 91),Z7743,(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),(R (R Z5386 u26 26) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2038,Z6442,Z2038,Z2038⟩,⟨(R Z2910 u128 128),Z7096,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4361 u91 91),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1364,Z5521,Z1364,Z1364⟩,⟨Z2254,Z6749,Z2254,Z2254⟩,⟨(R Z3100 u128 128),(R (R Z7226 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4672,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1653 96),(R Z5715 u106 106),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u111 Z2487 111),Z6863,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3527,Z7373,Z3527,Z3527⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z5274 u106 106),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u53 Z1877 53),Z6014,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2740 117),Z6966,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3727,Z7503,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4257 u26 26) u90 90),Z7777,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1134,(R (R Z5409 u26 26) u90 90),Z1134,Z1134⟩,⟨Z2068,Z6554,Z2068,Z2068⟩,⟨(R u121 Z2936 121),Z7135,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4490 u114 114),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1473,(R Z5547 u106 106),Z1473,Z1473⟩,⟨(R u111 (R u109 Z2322 109) 111),(R (R Z6778 u64 64) u128 128),(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7273,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4720,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1729,(R Z5770 u106 106),Z1729,Z1729⟩,⟨Z2585,Z6890,Z2585,Z2585⟩,⟨Z3577,Z7403,Z3577,Z3577⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5315 u26 26) u90 90) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1945,Z6142,Z1945,Z1945⟩,⟨(R u53 (R u22 Z2760 22) 53),Z7005,(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩,⟨Z3787,Z7578,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4291 u26 26) u90 90) u114 114),Z7819,(R u68 Z160 68)⟩,⟨Z1169,(R Z5447 u91 91),Z1169,Z1169⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z6670 u64 64) u128 128),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2999,(R (R Z7169 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z378 68),(R Z4553 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u22 (R u14 Z1508 14) 22),Z5586,(R u22 (R u14 Z1508 14) 22),(R u22 (R u14 Z1508 14) 22)⟩,⟨(R u14 Z2367 14),Z6808,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨Z3331,Z7301,Z3331,Z3331⟩⟩,⟨⟨(R u14 Z656 14),(R (R Z5206 u26 26) u90 90),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1802,Z5798,Z1802,Z1802⟩,⟨Z2667,Z6913,Z2667,Z2667⟩,⟨Z3641,Z7435,Z3641,Z3641⟩⟩,⟨⟨Z956,(R (R (R Z5334 u26 26) u90 90) u114 114),Z956,Z956⟩,⟨Z1969,Z6246,Z1969,Z1969⟩,⟨(R u53 Z2820 53),Z7040,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3831,Z7619,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4314 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1228 96),(R Z5474 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2212 u47 47),Z6726,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3039 121),Z7191,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z447 14),(R Z4600 u114 114),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u15 Z1573 15),Z5678,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u111 Z2444 111),Z6842,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3420,Z7344,Z3420,Z3420⟩⟩,⟨⟨(R u14 Z672 14),(R Z5229 u114 114),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u4 Z1834 4),(R Z5855 u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2714 u114 114),Z6935,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3689,Z7468,Z3689,Z3689⟩⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5363 u26 26) u90 90) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2003 u47 47),Z6326,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2878,Z7068,Z2878,Z2878⟩,⟨Z3875,(R (R Z7677 u64 64) u128 128),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R (R Z7704 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),(R (R Z5369 u26 26) u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u111 Z2011 111),Z6350,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨Z2891,Z7073,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4329 u91 91) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1280 121),(R (R Z5488 u91 91) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2221 111),Z6734,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R Z3073 u64 64),Z7196,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4616,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5694 u114 114),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2469,Z6848,Z2469,Z2469⟩,⟨Z3455,Z7357,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z708 15),Z5247,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u68 Z1851 68),Z5962,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2721 53),Z6941,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3710,(R (R Z7478 u64 64) u128 128),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4216 u106 106),(R (R Z7753 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1070 u86 86),(R (R Z5398 u26 26) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2052,Z6462,Z2052,Z2052⟩,⟨(R u57 Z2918 57),(R (R Z7117 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z304,(R Z4382 u106 106),Z304,Z304⟩,⟨(R Z1419 u32 32),Z5529,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2274,(R (R Z6763 u64 64) u128 128),Z2274,Z2274⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7243,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4680 u114 114),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5733,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2498,Z6870,Z2498,Z2498⟩,⟨Z3536,Z7383,Z3536,Z3536⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z5282,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u117 Z1903 117),Z6038,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2747 117),Z6975,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3759,Z7531,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4268 u26 26) u90 90),Z7789,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1152,(R (R Z5414 u26 26) u90 90),Z1152,Z1152⟩,⟨Z2076,Z6602,Z2076,Z2076⟩,⟨(R u121 Z2944 121),Z7141,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4505,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1479,Z5557,Z1479,Z1479⟩,⟨(R u111 (R u109 Z2336 109) 111),Z6784,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨Z3211,Z7283,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5193 u26 26) u90 90) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z5776 u106 106) u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2636,(R (R Z6900 u64 64) u128 128),Z2636,Z2636⟩,⟨Z3589,Z7416,Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R (R Z5321 u26 26) u90 90) u91 91) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z1950,(R (R Z6166 u64 64) u128 128),Z1950,Z1950⟩,⟨(R u117 Z2782 117),Z7016,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3801,Z7588,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4297 u26 26) u90 90),(R (R Z7832 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1179,(R Z5453 u91 91),Z1179,Z1179⟩,⟨Z2151,Z6694,Z2151,Z2151⟩,⟨(R u57 Z3010 57),Z7177,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4568 u106 106) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z5663 u106 106),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨Z2388,Z6821,Z2388,Z2388⟩,⟨Z3341,(R (R Z7319 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u14 Z661 14),(R Z5213 u91 91),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1814,Z5811,Z1814,Z1814⟩,⟨Z2677,Z6920,Z2677,Z2677⟩,⟨Z3671,Z7449,Z3671,Z3671⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z5339 u26 26) u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1974,Z6274,Z1974,Z1974⟩,⟨(R u117 Z2835 117),Z7053,(R u117 Z2835 117),(R u117 Z2835 117)⟩,⟨Z3839,Z7633,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R (R Z7729 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z5375 u26 26) u90 90) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u111 Z2020 111),(R (R Z6398 u64 64) u128 128),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨Z2898,Z7077,Z2898,Z2898⟩⟩,⟨⟨Z225,(R Z4344 u91 91),Z225,Z225⟩,⟨Z1346,(R Z5493 u91 91),Z1346,Z1346⟩,⟨(R u111 Z2234 111),Z6738,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3087,(R (R Z7201 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z506 15),(R Z4652 u114 114),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u96 Z1637 96),Z5699,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6854,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3462,Z7362,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z716 15),Z5261,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1859 68),Z5978,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2726 53),Z6946,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3718,Z7484,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4240,(R (R Z7762 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u22 Z1088 22),(R (R Z5402 u26 26) u90 90),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2059,Z6486,Z2059,Z2059⟩,⟨(R u57 Z2927 57),Z7123,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z329 u79 79),Z4408,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R (R Z1444 u90 90) u91 91),Z5535,(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2287,Z6768,Z2287,Z2287⟩,⟨(R Z3179 u64 64),Z7253,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4698,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1692 65),Z5744,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6880 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3542,(R (R Z7391 u64 64) u128 128),Z3542,Z3542⟩⟩,⟨⟨(R u96 Z804 96),Z5296,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6094,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2753,(R (R Z6991 u64 64) u128 128),Z2753,Z2753⟩,⟨Z3775,(R (R Z7551 u64 64) u128 128),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4278 u26 26) u90 90),Z7799,(R u4 Z151 4)⟩,⟨Z1156,(R Z5419 u91 91),Z1156,Z1156⟩,⟨Z2080,Z6638,Z2080,Z2080⟩,⟨(R u57 Z2948 57),(R (R Z7151 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4528,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1487,Z5570,Z1487,Z1487⟩,⟨Z2360,Z6788,Z2360,Z2360⟩,⟨(R (R Z3235 u47 47) u64 64),Z7294,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R (R (R Z5198 u26 26) u90 90) u106 106),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1779,(R Z5783 u106 106),Z1779,Z1779⟩,⟨Z2647,Z6906,Z2647,Z2647⟩,⟨Z3595,(R (R Z7422 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨Z928,(R (R (R Z5325 u26 26) u90 90) u91 91),Z928,Z928⟩,⟨Z1961,Z6190,Z1961,Z1961⟩,⟨(R u53 Z2807 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3809,Z7600,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4304 u26 26) u90 90),Z7844,(R u68 Z169 68)⟩,⟨(R u22 Z1185 22),(R Z5460 u91 91),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2159,Z6713,Z2159,Z2159⟩,⟨(R u57 Z3014 57),Z7182,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4580 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1566,(R Z5668 u106 106),Z1566,Z1566⟩,⟨(R u111 (R u109 Z2430 109) 111),Z6829,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨Z3355,Z7333,Z3355,Z3355⟩⟩,⟨⟨(R u14 Z665 14),(R Z5219 u91 91),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1818,(R Z5842 u114 114),Z1818,Z1818⟩,⟨Z2698,Z6925,Z2698,Z2698⟩,⟨Z3677,Z7456,Z3677,Z3677⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5356 u26 26) u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1978,Z6294,Z1978,Z1978⟩,⟨(R u117 Z2845 117),Z7058,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3859,Z7656,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3930,Z7737,(R u65 Z27 65)⟩,⟨(R u53 (R u22 Z1027 22) 53),(R (R (R Z5379 u26 26) u90 90) u106 106),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨Z2030,Z6422,Z2030,Z2030⟩,⟨(R Z2907 u128 128),Z7086,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4356 u91 91),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1353,(R Z5501 u91 91),Z1353,Z1353⟩,⟨Z2245,Z6744,Z2245,Z2245⟩,⟨Z3094,Z7218,Z3094,Z3094⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4666,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1644 96),Z5707,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u111 Z2482 111),Z6859,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3489,Z7366,Z3489,Z3489⟩⟩,⟨⟨(R (R u15 Z727 15) u47 47),(R (R Z5271 u106 106) u114 114),(R (R u15 Z727 15) u47 47),(R (R u15 Z727 15) u47 47)⟩,⟨(R u68 Z1864 68),Z6002,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2736 53),Z6962,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3724,Z7491,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z88,Z4252,Z7771,Z88⟩,⟨(R u22 Z1101 22),(R (R (R Z5406 u26 26) u90 90) u114 114),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2065,Z6514,Z2065,Z2065⟩,⟨(R u121 Z2932 121),Z7129,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z334,(R Z4476 u106 106),Z334,Z334⟩,⟨Z1470,Z5540,Z1470,Z1470⟩,⟨(R Z2292 u106 106),Z6774,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3183,Z7261,Z3183,Z3183⟩⟩,⟨⟨(R u68 Z574 68),Z4712,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1706,(R Z5759 u106 106),Z1706,Z1706⟩,⟨Z2581,Z6886,Z2581,Z2581⟩,⟨Z3550,Z7399,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z845 65),Z5305,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,Z6122,Z1937,Z1937⟩,⟨(R u53 (R u22 Z2757 22) 53),Z7001,(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩,⟨Z3782,Z7568,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4288 u26 26) u90 90),(R (R Z7811 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1163,(R Z5430 u91 91),Z1163,Z1163⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6658,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2954 57),(R (R Z7162 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4545,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1498 u125 125),Z5582,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u14 Z2364 14),Z6797,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7298,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z5203 u26 26) u90 90),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1789,(R Z5788 u106 106),Z1789,Z1789⟩,⟨Z2661,Z6910,Z2661,Z2661⟩,⟨Z3632,Z7429,Z3632,Z3632⟩⟩,⟨⟨Z944,(R (R (R Z5330 u26 26) u90 90) u106 106),Z944,Z944⟩,⟨Z1966,Z6226,Z1966,Z1966⟩,⟨(R u53 Z2817 53),(R (R Z7036 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3828,(R (R Z7611 u64 64) u128 128),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4309 u26 26) u90 90),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1216 96),(R (R Z5468 u91 91) u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2191,Z6721,Z2191,Z2191⟩,⟨(R u121 Z3028 121),(R (R Z7187 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4585 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u15 Z1570 15),Z5673,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u111 (R u109 Z2438 109) 111),Z6835,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3385,Z7339,Z3385,Z3385⟩⟩,⟨⟨(R u14 Z669 14),(R Z5225 u106 106),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u4 Z1828 4),Z5848,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2709,(R (R Z6931 u64 64) u128 128),Z2709,Z2709⟩,⟨Z3684,Z7463,Z3684,Z3684⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5360 u26 26) u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1998 u47 47),Z6310,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2859,Z7064,Z2859,Z2859⟩,⟨Z3868,(R (R Z7666 u64 64) u128 128),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4195 u91 91),Z7744,(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),(R (R Z5387 u26 26) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2039,(R (R Z6446 u64 64) u128 128),Z2039,Z2039⟩,⟨(R Z2911 u128 128),Z7098,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z281,(R Z4364 u91 91),Z281,Z281⟩,⟨Z1367,(R Z5522 u106 106),Z1367,Z1367⟩,⟨Z2264,Z6751,Z2264,Z2264⟩,⟨(R Z3101 u128 128),Z7228,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4674 u114 114),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5718,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u111 Z2489 111),Z6864,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3528,(R (R Z7376 u64 64) u128 128),Z3528,Z3528⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z5275 u106 106),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u53 Z1881 53),Z6022,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2741 117),Z6967,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3729,(R (R Z7511 u64 64) u128 128),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4258 u26 26) u90 90),(R (R Z7781 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1135,(R (R Z5410 u26 26) u90 90),Z1135,Z1135⟩,⟨Z2070,(R (R Z6566 u64 64) u128 128),Z2070,Z2070⟩,⟨(R u121 Z2937 121),(R (R Z7136 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4492 u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1474,(R Z5549 u106 106),Z1474,Z1474⟩,⟨(R u111 (R u109 Z2323 109) 111),Z6780,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7274,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4726,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1734,(R Z5772 u106 106),Z1734,Z1734⟩,⟨Z2613,Z6892,Z2613,Z2613⟩,⟨Z3579,(R (R Z7410 u64 64) u128 128),Z3579,Z3579⟩⟩,⟨⟨Z859,(R (R (R Z5316 u26 26) u90 90) u91 91),Z859,Z859⟩,⟨Z1946,Z6146,Z1946,Z1946⟩,⟨(R u53 Z2761 53),Z7007,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3789,Z7579,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4292 u26 26) u90 90) u114 114),(R (R Z7822 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1174,(R (R Z5448 u91 91) u114 114),Z1174,Z1174⟩,⟨Z2138,Z6674,Z2138,Z2138⟩,⟨(R u57 Z3000 57),(R (R Z7172 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4554 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u22 Z1509 22),(R Z5657 u114 114),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u14 Z2368 14),Z6809,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3333,Z7302,Z3333,Z3333⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z5207 u26 26) u90 90),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1803,Z5800,Z1803,Z1803⟩,⟨Z2668,Z6915,Z2668,Z2668⟩,⟨Z3642,Z7439,Z3642,Z3642⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z5335 u26 26) u90 90),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1970,Z6250,Z1970,Z1970⟩,⟨(R u53 Z2821 53),Z7042,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3832,(R (R Z7622 u64 64) u128 128),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4316 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1231 u86 86),(R (R Z5475 u91 91) u114 114),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R Z2214 u47 47),Z6727,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3050 u91 91),Z7192,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u14 Z453 14),Z4604,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u96 Z1581 96),(R Z5687 u114 114),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z6843,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3427,Z7347,Z3427,Z3427⟩⟩,⟨⟨(R u14 Z676 14),Z5231,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u4 Z1836 4),(R Z5860 u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2715 u114 114),Z6936,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3691,Z7469,Z3691,Z3691⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z5364 u26 26) u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u111 Z2005 111),Z6330,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R Z2880 u64 64),Z7069,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3876,(R (R Z7681 u64 64) u128 128),Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30695 ok30695)
