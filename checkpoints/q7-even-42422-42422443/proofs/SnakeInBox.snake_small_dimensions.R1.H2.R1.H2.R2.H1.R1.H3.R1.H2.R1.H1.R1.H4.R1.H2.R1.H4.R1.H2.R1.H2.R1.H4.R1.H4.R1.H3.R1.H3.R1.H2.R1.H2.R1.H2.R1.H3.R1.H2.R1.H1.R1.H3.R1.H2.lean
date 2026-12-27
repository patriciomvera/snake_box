import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s20322 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 837765192095219756) (lf 286731) (lf 286731)) (node (lf 97318524477583) (lf 1044959918186889238) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804653068487) (lf 104466222546992) (lf 135804653068487) (lf 135804653068487)) (lf 3162391)) (node (node (lf 81605370723237347941498886) (lf 819750798149206062) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3825655861) (lf 15235530940) (lf 3825655861) (lf 3825655861)) (lf 811043) (lf 3391845)) (node (node (lf 5973155865) (lf 100064014762038) (lf 5973155865) (lf 5973155865)) (node (lf 127008023109831) (lf 855771899660337166) (lf 127008023109831) (lf 127008023109831)) (lf 7584194661) (lf 8926494764)) (node (node (lf 56628003266595) (lf 1035947768579670106) (lf 56628003266595) (lf 56628003266595)) (node (lf 44535523106831) (lf 999895884366217238) (lf 44535523106831) (lf 44535523106831)) (lf 16443547829) (lf 927853682484691020))) (node (node (node (lf 565253) (lf 981884780365135916) (lf 565253) (lf 565253)) (node (lf 11879694480) (lf 1022418281220735008) (lf 11879694480) (lf 11879694480)) (node (lf 51133398212635) (lf 122058542874680) (lf 51133398212635) (lf 51133398212635)) (lf 3309873)) (node (node (lf 5436088337) (lf 1035923579323858990) (lf 5436088337) (lf 5436088337)) (node (lf 11585104749883086422042) (lf 124809469542470) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 9003074083391570215076) (lf 3441009)) (node (node (lf 10805747853) (lf 981886980865081402) (lf 10805747853) (lf 10805747853)) (node (lf 13490512069) (lf 7969930266636251168782) (lf 13490512069) (lf 13490512069)) (lf 7584210991) (lf 1035923578652311557)) (node (node (lf 3288670247) (lf 1022398488668962828) (lf 3288670247) (lf 3288670247)) (node (lf 1712209) (lf 891800691847462938) (lf 1712209) (lf 1712209)) (lf 2023609) (lf 981902375571374166))) (node (node (node (lf 1187975) (lf 112158642372652) (lf 1187975) (lf 1187975)) (node (lf 1482805) (lf 1022438072698765348) (lf 1482805) (lf 1482805)) (node (lf 68725718605901) (lf 127558248546408) (lf 68725718605901) (lf 68725718605901)) (lf 3350935)) (node (node (lf 12013707411) (lf 981883683269722164) (lf 12013707411) (lf 12013707411)) (node (lf 3825606689) (lf 7674566187574735667212) (lf 3825606689) (lf 3825606689)) (lf 62129454227497) (lf 3441021)) (node (node (lf 2214813711) (lf 981896877409255500) (lf 2214813711) (lf 2214813711)) (node (lf 13758980291) (lf 7231916391796985692180) (lf 13758980291) (lf 13758980291)) (lf 13577312604388730732592) (lf 98964972994612)) (node (node (lf 12416589993) (lf 1022407284896333838) (lf 12416589993) (lf 12416589993)) (node (lf 14027432081) (lf 122059749982234) (lf 14027432081) (lf 14027432081)) (lf 1711436586065756252) (lf 119855828140122))) (node (node (node (lf 1812045835) (lf 119855089664044) (lf 1812045835) (lf 1812045835)) (node (lf 31339772796967) (lf 990888681689284656) (lf 31339772796967) (lf 31339772796967)) (lf 14967054497) (lf 3342673)) (node (node (lf 84023517546404981246148614) (lf 927841587252805686) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 125907840311491) (lf 999880490666328078) (lf 125907840311491) (lf 125907840311491)) (lf 811083) (lf 100064618266668)) (node (node (lf 55528894341157) (lf 113258020077646) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132458639373) (lf 990874387567820822) (lf 51132458639373) (lf 51132458639373)) (lf 2023603) (lf 100063880069127)) (node (node (lf 26941055082509) (lf 1022431474555158548) (lf 26941055082509) (lf 26941055082509)) (node (lf 6241853461) (lf 8560262115688654241824) (lf 6241853461) (lf 6241853461)) (lf 3383707) (lf 126452159528967)))) (node (node (node (node (lf 1138823) (lf 95665028186156) (lf 1138823) (lf 1138823)) (node (lf 8781442908838841073806) (lf 124806918242330) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8191327264458147414166) (lf 972881984928546864) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227941)) (node (node (lf 927820697673220230) (lf 837765196524503086) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3825639449) (lf 14899724387) (lf 3825639449) (lf 3825639449)) (lf 1859747) (lf 3359079)) (node (node (lf 14563877015) (lf 8486421110491804434490) (lf 14563877015) (lf 14563877015)) (node (lf 8486466157489704943750) (lf 8117288046444081840142) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8389501029) (lf 8456077319)) (node (node (lf 88859811120682653817520134) (lf 119855224062042) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12322920480632667160590) (lf 122058542596118) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 8523800631) (lf 112158508154887))) (node (node (node (lf 1613957) (lf 100063880069164) (lf 1613957) (lf 1613957)) (node (lf 3691421747) (lf 1022425977802244128) (lf 3691421747) (lf 3691421747)) (node (lf 12765696388194831515674) (lf 14899724476) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3424567)) (node (node (lf 11879456911) (lf 819754096684089396) (lf 11879456911) (lf 11879456911)) (node (lf 1126004373065261234) (lf 1022438075651555408) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 108203214782563847118798886) (lf 3539313)) (node (node (lf 14832377997) (lf 1035930176393625658) (lf 14832377997) (lf 14832377997)) (node (lf 14027399365) (lf 675621309711040532) (lf 14027399365) (lf 14027399365)) (lf 8523735119) (lf 95666572329006)) (node (node (lf 3825541157) (lf 1022418279878557708) (lf 3825541157) (lf 3825541157)) (node (lf 62127843418185) (lf 1044923081459761178) (lf 62127843418185) (lf 62127843418185)) (lf 1908921) (lf 117656804786262))) (node (node (node (lf 1187973) (lf 113257214492716) (lf 1187973) (lf 1187973)) (node (lf 11363716796102272647188) (lf 1022425978204897318) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1810651) (lf 8560226107782356140102) (lf 1810651) (lf 1810651)) (lf 3473729)) (node (node (lf 945853788350218387) (lf 98964503134260) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 175925618933792) (lf 7674638245168773726220) (lf 175925618933792) (lf 175925618933792)) (lf 15638257833) (lf 3359103)) (node (node (lf 157232310468622) (lf 112158508449868) (lf 157232310468622) (lf 157232310468622)) (node (lf 14698537163) (lf 999895884231999508) (lf 14698537163) (lf 14698537163)) (lf 958515) (lf 98964973010996)) (node (node (lf 3154485291) (lf 1022424877082640398) (lf 3154485291) (lf 3154485291)) (node (lf 745555) (lf 7674638256163890004000) (lf 745555) (lf 745555)) (lf 1720444884832141422) (lf 1035953267547095140))) (node (node (node (lf 9597722763) (lf 125352647884844) (lf 9597722763) (lf 9597722763)) (node (lf 11437512781245968695318) (lf 1044959919931719728) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 1810649) (lf 3227993)) (node (node (lf 7896026202252887867526) (lf 963870384137617462) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1026930679425286276) (lf 7305586271203111387150) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1958125) (lf 113258757996588)) (node (node (lf 125905424130211) (lf 981902374833176662) (lf 125905424130211) (lf 125905424130211)) (node (lf 114912724082829) (lf 7231844335302459260950) (lf 114912724082829) (lf 114912724082829)) (lf 1859763) (lf 918836587491065914)) (node (node (lf 11068532859376786292748) (lf 124804636295190) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6241689621) (lf 7231916400593078714404) (lf 6241689621) (lf 6241689621)) (lf 3260681) (lf 8322416645)))) (node (node (node (node (lf 1204363) (lf 918833285130780716) (lf 1204363) (lf 1204363)) (node (lf 7583703087) (lf 124808529051674) (lf 7583703087) (lf 7583703087)) (node (lf 1777753) (lf 7969876242132420296752) (lf 1777753) (lf 1777753)) (lf 3375405)) (node (node (lf 1140973581) (lf 918829989951537198) (lf 1140973581) (lf 1140973581)) (node (lf 12416622761) (lf 1022431477776384068) (lf 12416622761) (lf 12416622761)) (lf 107598678076773038304280644) (lf 3342697)) (node (node (lf 14564139161) (lf 8486430117691059191866) (lf 14564139161) (lf 14564139161)) (node (lf 5973286983) (lf 7674638246268285353998) (lf 5973286983) (lf 5973286983)) (lf 8389500973) (lf 819750798618968110)) (node (node (lf 127005338427555) (lf 125352647983204) (lf 127005338427555) (lf 127005338427555)) (node (lf 122609573945487) (lf 7969930271034297679894) (lf 122609573945487) (lf 122609573945487)) (lf 2023655) (lf 981897977524863054))) (node (node (node (lf 319495) (lf 1035930175722176556) (lf 319495) (lf 319495)) (node (lf 12282405043) (lf 124809469231136) (lf 12282405043) (lf 12282405043)) (node (lf 9224371956933029675210) (lf 972885284402954308) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3309881)) (node (node (lf 14026940557) (lf 8486430114392524308532) (lf 14026940557) (lf 14026940557)) (node (lf 12685107381) (lf 124809469689944) (lf 12685107381) (lf 12685107381)) (lf 9076870068535266394278) (lf 3539315)) (node (node (lf 14832607381) (lf 102263038115898) (lf 14832607381) (lf 14832607381)) (node (lf 8560262142083443769540) (lf 720657306387431444) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040911023) (lf 918833288956182580)) (node (node (lf 7046897705) (lf 1022431474018287628) (lf 7046897705) (lf 7046897705)) (node (lf 101553901283135817486237712) (lf 122057602236442) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1024123) (lf 117656670683222))) (node (node (node (lf 1384593) (lf 1026938369496236076) (lf 1384593) (lf 1384593)) (node (lf 101716973625493) (lf 1022418282294476848) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967070927) (lf 999917878491414608) (lf 14967070927) (lf 14967070927)) (lf 3342663)) (node (node (lf 10182836929063844724740) (lf 837769594705231926) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 13624713411) (lf 122058542514188) (lf 13624713411) (lf 13624713411)) (lf 909421) (lf 3473791)) (node (node (lf 270353) (lf 963883577471844430) (lf 270353) (lf 270353)) (node (lf 1679437) (lf 122058542579732) (lf 1679437) (lf 1679437)) (lf 811059) (lf 918834388467810358)) (node (node (lf 3154468899) (lf 124809469083662) (lf 3154468899) (lf 3154468899)) (node (lf 14430134467) (lf 122058408460320) (lf 14430134467) (lf 14430134467)) (lf 1720444884832141422) (lf 125353252061284))) (node (node (node (lf 1155085) (lf 126452293746732) (lf 1155085) (lf 1155085)) (node (lf 105015777091735) (lf 1022435875017654328) (lf 105015777091735) (lf 105015777091735)) (lf 1777873) (lf 3440987)) (node (node (lf 2214797335) (lf 981884782781349942) (lf 2214797335) (lf 2214797335)) (node (lf 56630687899719) (lf 792711602964217870) (lf 56630687899719) (lf 56630687899719)) (lf 1958115) (lf 126450682658821)) (node (node (lf 1026913085091496068) (lf 1035945570361720918) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8707854109071898132676) (lf 8117288050842128351254) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8389566565) (lf 102263641997370)) (node (node (lf 26941189316623) (lf 1022418280549646358) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 104466222448676) (lf 1761367) (lf 1761367)) (lf 3195149) (lf 8926511216)))) (node (node (node (node (lf 1089541) (lf 837769590141796396) (lf 1089541) (lf 1089541)) (node (lf 91882494582086001678942224) (lf 127558583386138) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14564384969) (lf 8117540266714912718896) (lf 14564384969) (lf 14564384969)) (lf 3359023)) (node (node (lf 2214731789) (lf 8412697177994545545262) (lf 2214731789) (lf 2214731789)) (node (lf 1414197357163462698) (lf 1044959921273897028) (lf 1414197357163462698) (lf 1414197357163462698)) (lf 9003074085041039229124) (lf 3539307)) (node (node (lf 6107127819) (lf 963872582355566650) (lf 6107127819) (lf 6107127819)) (node (lf 7047028805) (lf 7969876223440722624526) (lf 7047028805) (lf 7047028805)) (lf 1957999) (lf 927837189810274350)) (node (node (lf 8486285992611741450374) (lf 126452293828710) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8191291231262545068174) (lf 1044957169407819798) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16577781943) (lf 113258758373454))) (node (node (node (lf 1368199) (lf 927853678659469356) (lf 1368199) (lf 1368199)) (node (lf 12550856883) (lf 1022418281489170468) (lf 12550856883) (lf 12550856883)) (node (lf 1126021967331868874) (lf 122059750883408) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3440955)) (node (node (lf 1543675923) (lf 963869284625989684) (lf 1543675923) (lf 1543675923)) (node (lf 105015844192430) (lf 6493920523659648335884) (lf 105015844192430) (lf 105015844192430)) (lf 62129454243941) (lf 3219847)) (node (node (lf 120958896832660) (lf 963882478765523020) (lf 120958896832660) (lf 120958896832660)) (node (lf 6107553867) (lf 7969714097152671875092) (lf 6107553867) (lf 6107553867)) (lf 62129454063665) (lf 1035926877187244037)) (node (node (lf 15637749927) (lf 1044959917515800588) (lf 15637749927) (lf 15637749927)) (node (lf 14027448525) (lf 972885277557686298) (lf 14027448525) (lf 14027448525)) (lf 2056411) (lf 1035947770123173978))) (node (node (node (lf 1646761) (lf 117656200593452) (lf 1646761) (lf 1646761)) (node (lf 9002857885867424759956) (lf 1022424879364341808) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1827037) (lf 3490127)) (node (node (lf 1237015) (lf 918834387998048310) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 5534689832924518449166) (lf 1613893) (lf 1613893)) (lf 892971) (lf 95666437472300)) (node (node (lf 3422871587) (lf 981897976920883278) (lf 3422871587) (lf 3422871587)) (node (lf 51132727140421) (lf 104463671181334) (lf 51132727140421) (lf 51132727140421)) (lf 2007251) (lf 1035927978779656246)) (node (node (lf 12550791339) (lf 1022408384810631188) (lf 12550791339) (lf 12550791339)) (node (lf 981902380672499858) (lf 7969930276531855818784) (lf 981902380672499858) (lf 981902380672499858)) (lf 3416479) (lf 126452763590758))) (node (node (node (lf 918813498284261508) (lf 8412526041208705155118) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9076653869361651925142) (lf 124807724630084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 999920078052524192) (lf 3277149)) (node (node (lf 3825410069) (lf 1026920779055136822) (lf 3825410069) (lf 3825410069)) (node (lf 56630687948871) (lf 936826793187557390) (lf 56630687948871) (lf 56630687948871)) (lf 1859755) (lf 8926396460)) (node (node (lf 1368103) (lf 8486529214475047567450) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 855780696290361366) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7852564533) (lf 102263642095674)) (node (node (lf 11142328842871013425166) (lf 1022425977131155478) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 12618104419007622332438) (lf 7969786164642314584102) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3162383) (lf 8456732679))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 918829986595848236) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015240155279) (lf 124805307432986) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609976533143) (lf 990895283926433840) (lf 122609976533143) (lf 122609976533143)) (lf 3490079)) (node (node (lf 113811198713999) (lf 7600896323561772761134) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825655849) (lf 124807724646468) (lf 3825655849) (lf 3825655849)) (lf 1876195) (lf 3424613)) (node (node (lf 10268893333) (lf 100064014860342) (lf 10268893333) (lf 10268893333)) (node (lf 7896134315035445444742) (lf 7231844330904412749838) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8389533805) (lf 8321859591)) (node (node (lf 56628540203047) (lf 1035947769384976474) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322920481182758551622) (lf 990895282181603350) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 2023543) (lf 112159112429644))) (node (node (node (lf 1155205) (lf 1026920777309929516) (lf 1155205) (lf 1155205)) (node (lf 97318457376912) (lf 124807187529760) (lf 97318457376912) (lf 97318457376912)) (node (lf 12765696388745191374922) (lf 8560280143281303289912) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3391797)) (node (node (lf 5436219409) (lf 95665834033198) (lf 5436219409) (lf 5436219409)) (node (lf 105016045559987) (lf 138003609075782) (lf 105016045559987) (lf 105016045559987)) (lf 1892455) (lf 3457393)) (node (node (lf 12684894357) (lf 981886981670387770) (lf 12684894357) (lf 12684894357)) (node (lf 14027399367) (lf 999917874062229518) (lf 14027399367) (lf 14027399367)) (lf 8523735143) (lf 95666438012974)) (node (node (lf 3825541159) (lf 1022405085738827788) (lf 3825541159) (lf 3825541159)) (node (lf 62127843434573) (lf 936836688792256538) (lf 62127843434573) (lf 62127843434573)) (lf 2007257) (lf 1026938369496236037))) (node (node (node (lf 1253511) (lf 963883575726948396) (lf 1253511) (lf 1253511)) (node (lf 31339638464533) (lf 1044959919126413348) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389369933) (lf 999907982081310788) (lf 8389369933) (lf 8389369933)) (lf 3375425)) (node (node (lf 14161191059) (lf 1026919679409291316) (lf 14161191059) (lf 14161191059)) (node (lf 21475295280) (lf 8117288045344570212364) (lf 21475295280) (lf 21475295280)) (lf 13282128667113555558440) (lf 3473789)) (node (node (lf 2214780943) (lf 1026932872743518284) (lf 2214780943) (lf 2214780943)) (node (lf 14698520779) (lf 7674638249566820237332) (lf 14698520779) (lf 14698520779)) (lf 974965) (lf 98964368424967)) (node (node (lf 15637815465) (lf 1022408384407977998) (lf 15637815465) (lf 15637815465)) (node (lf 941365585509941392) (lf 122060555386906) (lf 941365585509941392) (lf 941365585509941392)) (lf 1711436586065690716) (lf 119855223881733))) (node (node (node (lf 2885787659) (lf 119855223881772) (lf 2885787659) (lf 2885787659)) (node (lf 31339772698647) (lf 1022438073504071728) (lf 31339772698647) (lf 31339772698647)) (lf 1827025) (lf 3424597)) (node (node (lf 118209782161559) (lf 8412679167994082541622) (lf 118209782161559) (lf 118209782161559)) (node (lf 125907840344261) (lf 6493929531958414721038) (lf 125907840344261) (lf 125907840344261)) (lf 811051) (lf 102263507337260)) (node (node (lf 88253503491431971867082756) (lf 113258154295374) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 100344827939109294114947140) (lf 122055857225750) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2056419) (lf 100064618840118)) (node (node (lf 11068262641749675245580) (lf 1022435872601735188) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5973254165) (lf 999920074293477408) (lf 5973254165) (lf 5973254165)) (lf 3178761) (lf 126452897906790)))) (node (node (node (node (lf 1204359) (lf 95665833492524) (lf 1204359) (lf 1204359)) (node (lf 1450033) (lf 15235252250) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571222) (lf 990896383438061616) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162407)) (node (node (lf 927837190414786694) (lf 837765196658720814) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11511025036863824265240) (lf 15235530942) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1876069) (lf 3424615)) (node (node (lf 12416393365) (lf 918836586081779770) (lf 12416393365) (lf 12416393365)) (node (lf 1646665) (lf 999887087736193038) (lf 1646665) (lf 1646665)) (lf 7315693645) (lf 9060728876)) (node (node (lf 96218610196643) (lf 119855224160346) (lf 96218610196643) (lf 96218610196643)) (node (lf 114912858300559) (lf 7969876227838769135638) (lf 114912858300559) (lf 114912858300559)) (lf 7986798679) (lf 112159246745676))) (node (node (node (lf 1105927) (lf 100064014286892) (lf 1105927) (lf 1105927)) (node (lf 3959857203) (lf 1022431475360464928) (lf 3959857203) (lf 3959857203)) (node (lf 122610379350227) (lf 127556101046376) (lf 122610379350227) (lf 122610379350227)) (lf 3211577)) (node (node (lf 14026940559) (lf 7527109350565335220276) (lf 14026940559) (lf 14026940559)) (node (lf 1126004373065261226) (lf 124809469624400) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 108203214782563297027211302) (lf 3359091)) (node (node (lf 14832607393) (lf 1035930177198932026) (lf 14832607393) (lf 14832607393)) (node (lf 14564270277) (lf 5903633724897170210836) (lf 14564270277) (lf 14564270277)) (lf 8523735087) (lf 95665967710215)) (node (node (lf 7046766629) (lf 124807321583628) (lf 7046766629) (lf 7046766629)) (node (lf 62127843418129) (lf 104465416192026) (lf 62127843418129) (lf 62127843418129)) (lf 1777849) (lf 117656670666838))) (node (node (node (lf 1384581) (lf 113258019799084) (lf 1384581) (lf 1384581)) (node (lf 101716973740181) (lf 1022431475763118118) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832853197) (lf 999917877820325958) (lf 14832853197) (lf 14832853197)) (lf 3522881)) (node (node (lf 1220629) (lf 98964503232564) (lf 1220629) (lf 1220629)) (node (lf 4765294659) (lf 7969786150348663422988) (lf 4765294659) (lf 4765294659)) (lf 15638241481) (lf 3383707)) (node (node (lf 157231907782670) (lf 112158642667596) (lf 157231907782670) (lf 157231907782670)) (node (lf 13893197963) (lf 882809990501924884) (lf 13893197963) (lf 13893197963)) (lf 974947) (lf 98964502642695)) (node (node (lf 3020251171) (lf 1022425976594284558) (lf 3020251171) (lf 3020251171)) (node (lf 6107619411) (lf 8117360113933724549152) (lf 6107619411) (lf 6107619411)) (lf 1720444884832141422) (lf 125353251962980))) (node (node (node (lf 11476787339) (lf 125352782102572) (lf 11476787339) (lf 11476787339)) (node (lf 11437512780695877238806) (lf 124807187726392) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1810641) (lf 3277145)) (node (node (lf 963870386017198214) (lf 8412697182392592056374) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1026932878448541828) (lf 7674521152677973508110) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1941731) (lf 117656804573228)) (node (node (lf 125906229436579) (lf 981902374967394390) (lf 125906229436579) (lf 125906229436579)) (node (lf 121510062301381) (lf 7305631311597431685142) (lf 121510062301381) (lf 121510062301381)) (lf 1728691) (lf 927843786745823290)) (node (node (lf 11068532857727317475340) (lf 1022405086409916438) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12544308438262711205956) (lf 7969786163542802956324) (lf 12544308438262711205956) (lf 12544308438262711205956)) (lf 3293449) (lf 8926494832)))) (node (node (node (node (lf 1335435) (lf 98963563118636) (lf 1335435) (lf 1335435)) (node (lf 7583703085) (lf 124809065988122) (lf 7583703085) (lf 7583703085)) (node (lf 5973401625) (lf 8117450194722365145136) (lf 5973401625) (lf 5973401625)) (lf 3440941)) (node (node (lf 2214731791) (lf 927837189206294574) (lf 2214731791) (lf 2214731791)) (node (lf 12416622745) (lf 1022435875822960708) (lf 12416622745) (lf 12416622745)) (lf 107598678076773038304280612) (lf 3359083)) (node (node (lf 3959644179) (lf 927843786141843514) (lf 3959644179) (lf 3959644179)) (node (lf 7047028807) (lf 990895281644732430) (lf 7047028807) (lf 7047028807)) (lf 7315497005) (lf 819750798753185838)) (node (node (lf 127005875298467) (lf 125352782200932) (lf 127005875298467) (lf 127005875298467)) (node (lf 122609439695047) (lf 999913476552523798) (lf 122609439695047) (lf 122609439695047)) (lf 2023639) (lf 1035941173053407310))) (node (node (node (lf 581639) (lf 102262098051116) (lf 581639) (lf 581639)) (node (lf 12550840499) (lf 1044959918857977888) (lf 12550840499) (lf 12550840499)) (node (lf 1126021967399051474) (lf 990899682912469060) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3326265)) (node (node (lf 11879587985) (lf 927840487606960180) (lf 11879587985) (lf 11879587985)) (node (lf 12685099188) (lf 1044959922616074328) (lf 12685099188) (lf 12685099188)) (lf 9076843046387410583718) (lf 3252619)) (node (node (lf 14832607373) (lf 927853681746493516) (lf 14832607373) (lf 14832607373)) (node (lf 1663051) (lf 792714901499101204) (lf 1663051) (lf 1663051)) (lf 16040714415) (lf 918833289090400308)) (node (node (lf 11342766245) (lf 1022435872064864268) (lf 11342766245) (lf 11342766245)) (node (lf 12396716465226540220432) (lf 14899707930) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1040507) (lf 117656804900950))) (node (node (node (lf 1646737) (lf 1035945568885194796) (lf 1646737) (lf 1646737)) (node (lf 134702591025301) (lf 124807187660848) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967038159) (lf 999920077514702928) (lf 14967038159) (lf 14967038159)) (lf 3375437)) (node (node (lf 12147925139) (lf 8412634131997808754742) (lf 12147925139) (lf 12147925139)) (node (lf 14161584323) (lf 999906878811570188) (lf 14161584323) (lf 14161584323)) (lf 893027) (lf 3506559)) (node (node (lf 1319065) (lf 963883578277150798) (lf 1319065) (lf 1319065)) (node (lf 51132727140427) (lf 999907978860085268) (lf 51132727140427) (lf 51132727140427)) (lf 679987) (lf 981884783385329718)) (node (node (lf 3959808043) (lf 1044959917650018318) (lf 3959808043) (lf 3959808043)) (node (lf 14430134419) (lf 122058542678048) (lf 14430134419) (lf 14430134419)) (lf 3162371) (lf 125352647884807))) (node (node (node (lf 9887652990688889487364) (lf 8322416684) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101717107859607) (lf 1022438074040942648) (lf 101717107859607) (lf 101717107859607)) (lf 14564335777) (lf 3473755)) (node (node (lf 3825410071) (lf 8486529194683838267446) (lf 3825410071) (lf 3825410071)) (node (lf 47834057990211) (lf 104463134310414) (lf 47834057990211) (lf 47834057990211)) (lf 1958091) (lf 126452763508780)) (node (node (lf 8412526037914533249156) (lf 117656066588758) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8117504253868195217548) (lf 999887088273063958) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1024117) (lf 102262903357445)) (node (node (lf 11142049619144025096206) (lf 124807187447830) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 48934106488855) (lf 8117540260117842952228) (lf 48934106488855) (lf 48934106488855)) (lf 3244301) (lf 9060728944)))) (node (node (node (node (lf 106501) (lf 918834384642424876) (lf 106501) (lf 106501)) (node (lf 97318457376912) (lf 1022407286104293408) (lf 97318457376912) (lf 97318457376912)) (node (lf 1777865) (lf 999917876343930928) (lf 1777865) (lf 1777865)) (lf 3440943)) (node (node (lf 3288473613) (lf 981880384600621102) (lf 3288473613) (lf 3288473613)) (node (lf 1414197357163462682) (lf 1022431477910601798) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 9003074085041039229092) (lf 3285391)) (node (node (lf 6107389979) (lf 963872583160873018) (lf 6107389979) (lf 6107389979)) (node (lf 5973352521) (lf 8117450176030667472910) (lf 5973352521) (lf 5973352521)) (lf 7584211047) (lf 1026916379263352837)) (node (node (lf 8486322021408760414342) (lf 126452293927014) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781587041621250719886) (lf 792721498568917018) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16577650871) (lf 113258624172110))) (node (node (node (lf 1630343) (lf 981896874993221676) (lf 1630343) (lf 1630343)) (node (lf 12282388643) (lf 124807321780260) (lf 12282388643) (lf 12282388643)) (node (lf 1810525) (lf 990910678028746840) (lf 1810525) (lf 1810525)) (lf 3473723)) (node (node (lf 1812111379) (lf 963869284760207412) (lf 1812111379) (lf 1812111379)) (node (lf 12819316918) (lf 7674512144379207122956) (lf 12819316918) (lf 12819316918)) (lf 62129454243913) (lf 3375485)) (node (node (lf 120958896832652) (lf 963882478899740748) (lf 120958896832652) (lf 120958896832652)) (node (lf 6107521091) (lf 6493992585651732906004) (lf 6107521091) (lf 6107521091)) (lf 13577312605488510992464) (lf 1035926879268028468)) (node (node (lf 11879653541) (lf 1022399588314824718) (lf 11879653541) (lf 11879653541)) (node (lf 14027448521) (lf 990899676335603738) (lf 14027448521) (lf 14027448521)) (lf 2056379) (lf 119855828041818))) (node (node (node (lf 7379454317793767374980) (lf 1026940568519524396) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 9002839869819446395028) (lf 1022425978875985968) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14967087265) (lf 3178833)) (node (node (lf 5838675991) (lf 8412643139197063512118) (lf 5838675991) (lf 5838675991)) (node (lf 5167947843) (lf 666610811921399822) (lf 5167947843) (lf 5167947843)) (lf 909411) (lf 95666571690028)) (node (node (lf 11208532131) (lf 1026933973060452430) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 882787994900316182) (lf 44535388872717) (lf 44535388872717)) (lf 2007219) (lf 100064484524086)) (node (node (lf 11745452171) (lf 124807187431444) (lf 11745452171) (lf 11745452171)) (node (lf 6241804309) (lf 8117504229121800667168) (lf 6241804309) (lf 6241804309)) (lf 3482023) (lf 126452897808486))) (node (node (node (lf 1171471) (lf 810743597954924590) (lf 1171471) (lf 1171471)) (node (lf 9076626847213796245654) (lf 124807858847814) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 827491) (lf 3318163)) (node (node (lf 5972893717) (lf 1035927977370370102) (lf 5972893717) (lf 5972893717)) (node (lf 98531217821735768226848774) (lf 990869989521309710) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1663147) (lf 7516553223)) (node (node (lf 25841275035683) (lf 1026940569324912730) (lf 25841275035683) (lf 25841275035683)) (node (lf 8707854109071898083468) (lf 7674638250666331865110) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 958517) (lf 102263037575173)) (node (node (lf 11142328842320922066958) (lf 1022435872735952918) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119311441649815) (lf 122058542727206) (lf 119311441649815) (lf 119311441649815)) (lf 3211535) (lf 9060728956))))) (node (node (node (node (node (lf 1204357) (lf 963865983540641836) (lf 1204357) (lf 1204357)) (node (lf 105015105872015) (lf 124805710135322) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804653068439) (lf 882809992380973104) (lf 135804653068439) (lf 135804653068439)) (lf 3522847)) (node (node (lf 113811198697611) (lf 8043618181331607306286) (lf 113811198697611) (lf 113811198697611)) (node (lf 3825655833) (lf 124808529952848) (lf 3825655833) (lf 3825655833)) (lf 1892579) (lf 3457381)) (node (node (lf 10805780631) (lf 8043699252721969889338) (lf 10805780631) (lf 10805780631)) (node (lf 8486430125394151096454) (lf 7305631307199385174030) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7584194637) (lf 9060712492)) (node (node (lf 88858040197222780681601030) (lf 1035947769519194202) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100949364581849158054887438) (lf 122058408378390) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 8523800679) (lf 112158508154885))) (node (node (node (lf 1220741) (lf 1035927976698888236) (lf 1220741) (lf 1220741)) (node (lf 11879645328) (lf 124807321747488) (lf 11879645328) (lf 11879645328)) (node (lf 12765696388745191374874) (lf 107764891746372) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3424565)) (node (node (lf 9731956877) (lf 95665968250926) (lf 9731956877) (lf 9731956877)) (node (lf 105016045559979) (lf 1044959921408114758) (lf 105016045559979) (lf 105016045559979)) (lf 57731273252903) (lf 3482023)) (node (node (lf 14832378005) (lf 981886981804605498) (lf 14832378005) (lf 14832378005)) (node (lf 14564270279) (lf 8560262105793049591822) (lf 14564270279) (lf 14564270279)) (lf 7449927759) (lf 95666572230702)) (node (node (lf 7046766631) (lf 1022407284762116108) (lf 7046766631) (lf 7046766631)) (node (lf 62127843434569) (lf 990879885126008858) (lf 62127843434569) (lf 62127843434569)) (lf 2007225) (lf 1026938369496236039))) (node (node (node (lf 1384583) (lf 981897974504865836) (lf 1384583) (lf 1384583)) (node (lf 11363716797751741530148) (lf 1022413883576811558) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1567320846287716428) (lf 999913479639531588) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 3408193)) (node (node (lf 12013723795) (lf 1035926878664048692) (lf 12013723795) (lf 12013723795)) (node (lf 21475295264) (lf 6493992581253686394892) (lf 21475295264) (lf 21475295264)) (lf 15638257893) (lf 3506557)) (node (node (lf 1812127759) (lf 1026932873548824652) (lf 1812127759) (lf 1812127759)) (node (lf 13758980235) (lf 7969786154746709934100) (lf 13758980235) (lf 13758980235)) (lf 958563) (lf 98965107212340)) (node (node (lf 15637881001) (lf 1022413881966198798) (lf 15637881001) (lf 15637881001)) (node (lf 1728595) (lf 127558247841818) (lf 1728595) (lf 1728595)) (lf 14020088513050675347548) (lf 119855693938778))) (node (node (node (lf 5033271307) (lf 1035953265466703916) (lf 5033271307) (lf 5033271307)) (node (lf 30239992635415) (lf 122057602654256) (lf 30239992635415) (lf 30239992635415)) (lf 14966988961) (lf 3473749)) (node (node (lf 819738705199775878) (lf 8486466144289054965814) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 918844288368394372) (lf 855766402102116366) (lf 918844288368394372) (lf 918844288368394372)) (lf 614443) (lf 112159112134700)) (node (node (lf 88255274378863047984037892) (lf 113258154393678) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939109294114947084) (lf 6493974572352735019030) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2056403) (lf 100064484638774)) (node (node (lf 11068532859376786292772) (lf 1022438071625023508) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7852466197) (lf 1044957170078908448) (lf 7852466197) (lf 7852466197)) (lf 3211529) (lf 126452763705446)))) (node (node (node (node (lf 1335431) (lf 95665967710252) (lf 1335431) (lf 1335431)) (node (lf 3288719405) (lf 15235268634) (lf 3288719405) (lf 3288719405)) (node (lf 9076770979996205891734) (lf 122058542809136) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3309863)) (node (node (lf 927837190347636870) (lf 918829989012013102) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12416639157) (lf 127558584090728) (lf 12416639157) (lf 12416639157)) (lf 64328477483045) (lf 3457383)) (node (node (lf 14563877013) (lf 918836586887086138) (lf 14563877013) (lf 14563877013)) (node (lf 4899528773) (lf 8560009904213916385294) (lf 4899528773) (lf 4899528773)) (lf 7315693613) (lf 810743599364210734)) (node (node (lf 100616656707747) (lf 1035953266137808996) (lf 100616656707747) (lf 100616656707747)) (node (lf 122609573945543) (lf 8117450180428713984022) (lf 122609573945543) (lf 122609573945543)) (lf 7986798647) (lf 112159112544332))) (node (node (node (lf 122887) (lf 918836583665713196) (lf 122887) (lf 122887)) (node (lf 3959873587) (lf 1022435873407041568) (lf 3959873587) (lf 3959873587)) (node (lf 121510733439179) (lf 990906279848018000) (lf 121510733439179) (lf 121510733439179)) (lf 3227961)) (node (node (lf 10805715085) (lf 918833288352202804) (lf 10805715085) (lf 10805715085)) (node (lf 1126003273486450858) (lf 1044959922079203408) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 128108608413863) (lf 3391859)) (node (node (lf 12684796045) (lf 102262903799866) (lf 12684796045) (lf 12684796045)) (node (lf 15638012101) (lf 7231799298206673846292) (lf 15638012101) (lf 15638012101)) (lf 7449731119) (lf 819754097153851444)) (node (node (lf 3825606697) (lf 1022424876948422668) (lf 3825606697) (lf 3825606697)) (node (lf 12396716465226540220488) (lf 936845484885409818) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 15638143161) (lf 117656066375687))) (node (node (node (lf 1646725) (lf 113258154016812) (lf 1646725) (lf 1646725)) (node (lf 103916265447589) (lf 1022435873809694758) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810637) (lf 8560262136579375169606) (lf 1810637) (lf 1810637)) (lf 3547567)) (node (node (lf 3556941843) (lf 7527109351664846848054) (lf 3556941843) (lf 3556941843)) (node (lf 97322144410151951708749891) (lf 8117360102938608271372) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 15638241449) (lf 3408255)) (node (node (lf 1318945) (lf 112158642765900) (lf 1318945) (lf 1318945)) (node (lf 14698504387) (lf 972881983049498644) (lf 14698504387) (lf 14698504387)) (lf 974931) (lf 98965107228724)) (node (node (lf 3959791659) (lf 1022431474152505358) (lf 3959791659) (lf 3959791659)) (node (lf 6107586627) (lf 999895885037305888) (lf 6107586627) (lf 6107586627)) (lf 210015244730486) (lf 125353386180708))) (node (node (node (lf 13624270987) (lf 126451354222636) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957911) (lf 1022424879901212728) (lf 101717107957911) (lf 101717107957911)) (lf 14832771233) (lf 3359067)) (node (node (lf 963870385950048390) (lf 981884781841825846) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1026932878649892996) (lf 8117243010447808053262) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1941707) (lf 119855827861548)) (node (node (lf 125906229469349) (lf 8486529212276024311894) (lf 125906229469349) (lf 125906229469349)) (node (lf 130306155323533) (lf 7674566193072293806102) (lf 130306155323533) (lf 130306155323533)) (lf 9224480056518695862450) (lf 963872583764852794)) (node (node (lf 11068532859376786243596) (lf 1022408384944848918) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12544308438262711205908) (lf 8117360116132747804708) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 3326217) (lf 8322416647)))) (node (node (node (node (lf 1335443) (lf 98964368425004) (lf 1335443) (lf 1335443)) (node (lf 7583703081) (lf 124809334456346) (lf 7583703081) (lf 7583703081)) (node (lf 1549287205854838808) (lf 999906881227489328) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3457325)) (node (node (lf 3288473615) (lf 8486466139891008454702) (lf 3288473615) (lf 3288473615)) (node (lf 833265998702641304) (lf 1022438074846249028) (lf 833265998702641304) (lf 833265998702641304)) (lf 107598678076771388835266596) (lf 3391851)) (node (node (lf 6107127827) (lf 927843786276061242) (lf 6107127827) (lf 6107127827)) (node (lf 5436416069) (lf 122058408312846) (lf 5436416069) (lf 5436416069)) (lf 15906676941) (lf 837765197128482862)) (node (node (lf 127005875364007) (lf 125352782299236) (lf 127005875364007) (lf 127005875364007)) (node (lf 122609439662223) (lf 8560262110191096102934) (lf 122609439662223) (lf 122609439662223)) (lf 2023607) (lf 113258624057422))) (node (node (node (lf 1171591) (lf 102262903357484) (lf 1171591) (lf 1171591)) (node (lf 12148170915) (lf 1022408385884373028) (lf 12148170915) (lf 12148170915)) (node (lf 1126021967399051466) (lf 122059079794758) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3359035)) (node (node (lf 14027202705) (lf 927840487741177908) (lf 14027202705) (lf 14027202705)) (node (lf 105015911309487) (lf 1044959922884509788) (lf 105015911309487) (lf 105015911309487)) (lf 9076870067985174806694) (lf 3449251)) (node (node (lf 103364831641740) (lf 8486466156383682871372) (lf 103364831641740) (lf 103364831641740)) (node (lf 5302231115) (lf 882786895388688404) (lf 5302231115) (lf 5302231115)) (lf 131407076245678) (lf 1026919680013271092)) (node (node (lf 11879653543) (lf 1022438071088152588) (lf 11879653543) (lf 11879653543)) (node (lf 12396716465226540187664) (lf 14899724314) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1007707) (lf 1026940570734198874))) (node (node (node (lf 1384601) (lf 117655261069356) (lf 1384601) (lf 1384601)) (node (lf 103915996881045) (lf 104465416609840) (lf 103915996881045) (lf 103915996881045)) (lf 122610245099727) (lf 3457357)) (node (node (lf 12147957909) (lf 918834387058524214) (lf 12147957909) (lf 12147957909)) (node (lf 13624729795) (lf 999913475881435148) (lf 13624729795) (lf 13624729795)) (lf 1007725) (lf 3539327)) (node (node (lf 1319057) (lf 981897975981359182) (lf 1319057) (lf 1319057)) (node (lf 44535388921869) (lf 999913476418306068) (lf 44535388921869) (lf 44535388921869)) (lf 111830139851395718072385586) (lf 1026920779524898870)) (node (node (lf 3959775267) (lf 124804502077460) (lf 3959775267) (lf 3959775267)) (node (lf 14698569923) (lf 7674728328156437577760) (lf 14698569923) (lf 14698569923)) (lf 3195139) (lf 125353386279012))) (node (node (node (lf 9887797105876965343236) (lf 8456634412) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 135802102669463) (lf 124809469427768) (lf 135802102669463) (lf 135802102669463)) (lf 1777825) (lf 3490139)) (node (node (lf 5972893719) (lf 1026920778115612726) (lf 5972893719) (lf 5972893719)) (node (lf 56630151012419) (lf 882783596853805070) (lf 56630151012419) (lf 56630151012419)) (lf 1958059) (lf 126452897726508)) (node (node (lf 1026919682161262724) (lf 117656200806486) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8707800064226900869260) (lf 8560009908611962896406) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8389566517) (lf 102263507877946)) (node (node (lf 11142328842871013457958) (lf 124807321665558) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 12618104419557713788998) (lf 8560280132286187012132) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3293453) (lf 8456732677)))) (node (node (node (node (lf 172037) (lf 927841584031383596) (lf 172037) (lf 172037)) (node (lf 11879694504) (lf 1022408385615937568) (lf 11879694504) (lf 11879694504)) (node (lf 1777817) (lf 8560262124484747264048) (lf 1777817) (lf 1777817)) (lf 3457327)) (node (node (lf 5435957261) (lf 981880384734838830) (lf 5435957261) (lf 5435957261)) (node (lf 1414197357163397146) (lf 1022435875957178438) (lf 1414197357163397146) (lf 1414197357163397146)) (lf 8707908163813707907236) (lf 3375473)) (node (node (lf 50031738707987) (lf 963872583295090746) (lf 50031738707987) (lf 50031738707987)) (node (lf 7047094345) (lf 999906878945787918) (lf 7047094345) (lf 7047094345)) (lf 8523751535) (lf 1026916381478387758)) (node (node (lf 1384489) (lf 8456732784) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125297806) (lf 104464342319130) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2023657) (lf 113258154016775))) (node (node (node (lf 598033) (lf 112157702848556) (lf 598033) (lf 598033)) (node (lf 12550824099) (lf 1022424878559035428) (lf 12550824099) (lf 12550824099)) (node (lf 6241869901) (lf 122060287754328) (lf 6241869901) (lf 6241869901)) (lf 3506491)) (node (node (lf 1812127763) (lf 981883682330198068) (lf 1812127763) (lf 1812127763)) (node (lf 12819316910) (lf 6493974566855176880140) (lf 12819316910) (lf 12819316910)) (lf 62129454243881) (lf 3391869)) (node (node (lf 120958896734348) (lf 981896876469731404) (lf 120958896734348) (lf 120958896734348)) (node (lf 6107521035) (lf 8117306064141126238228) (lf 6107521035) (lf 6107521035)) (lf 13577312605488510992432) (lf 98964972896308)) (node (node (lf 12416524453) (lf 124804099424270) (lf 12416524453) (lf 12416524453)) (node (lf 14027448465) (lf 936857579513495578) (lf 14027448465) (lf 14027448465)) (lf 14020088513050675347548) (lf 119855693922394))) (node (node (node (lf 1138699) (lf 1035947767908483116) (lf 1138699) (lf 1138699)) (node (lf 9002857884217955877012) (lf 1022431476434206768) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14967054545) (lf 3211601)) (node (node (lf 5838659603) (lf 927841586313281590) (lf 5838659603) (lf 5838659603)) (node (lf 6778560579) (lf 5903624714399380570126) (lf 6778560579) (lf 6778560579)) (lf 909387) (lf 98964972404780)) (node (node (lf 8338730055520019054755) (lf 1035941171509903438) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 59929625501773) (lf 891795194289274902) (lf 59929625501773) (lf 59929625501773)) (lf 2023651) (lf 100064618741814)) (node (node (lf 12550758563) (lf 124807321649172) (lf 12550758563) (lf 12550758563)) (node (lf 6241853509) (lf 999913477223612448) (lf 6241853509) (lf 6241853509)) (lf 3514795) (lf 126452159528965))) (node (node (node (lf 3154255887) (lf 810743598760230958) (lf 3154255887) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 124809066807384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 843875) (lf 3514795)) (node (node (lf 3825475609) (lf 1035927978175676470) (lf 3825475609) (lf 3825475609)) (node (lf 127007083520195) (lf 122055320354830) (lf 127007083520195) (lf 127007083520195)) (lf 9224444023323630321834) (lf 9060614188)) (node (node (lf 30239724216359) (lf 1026940570130219098) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 7969786155846221561878) (lf 1695823) (lf 1695823)) (lf 2007269) (lf 102263507894330)) (node (node (lf 105015240155307) (lf 1022438071759241238) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609976631495) (lf 8560262118987189125158) (lf 122609976631495) (lf 122609976631495)) (lf 3178773) (lf 810743593928343596))))) (node (node (node (node (node (lf 1597573) (lf 1026916379263352876) (lf 1597573) (lf 1597573)) (node (lf 8781505959783715651750) (lf 124806381305882) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076798002144061571270) (lf 936853187909517360) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195173)) (node (node (lf 783705509597364358) (lf 837765195719196718) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3825639465) (lf 124809066823768) (lf 3825639465) (lf 3825639465)) (lf 1859779) (lf 3539301)) (node (node (lf 12416393367) (lf 8412634134196832010298) (lf 12416393367) (lf 12416393367)) (node (lf 8486466154191170060422) (lf 7674566188674247294990) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7584194605) (lf 8926511148)) (node (node (lf 88859811084653856798556166) (lf 119855089844314) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920481182758551566) (lf 990896381693231126) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 8523800663) (lf 112159112527948))) (node (node (node (lf 1351813) (lf 100063074762796) (lf 1351813) (lf 1351813)) (node (lf 1466419) (lf 1022424878290599968) (lf 1466419) (lf 1466419)) (node (lf 104576584816600607743361050) (lf 120959031279708) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3522869)) (node (node (lf 10805715087) (lf 95665968349230) (lf 10805715087) (lf 10805715087)) (node (lf 9224227824150620029098) (lf 1022435876628267088) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 108203214782563847118798918) (lf 3506545)) (node (node (lf 12684894349) (lf 1026922977944174650) (lf 12684894349) (lf 12684894349)) (node (lf 15638012103) (lf 999920073085517838) (lf 15638012103) (lf 15638012103)) (lf 7449927727) (lf 95666438111278)) (node (node (lf 3288670245) (lf 1022413881831981068) (lf 3288670245) (lf 3288670245)) (node (lf 62127843434513) (lf 122056528363546) (lf 62127843434513) (lf 62127843434513)) (lf 1908953) (lf 1035945571099918422))) (node (node (node (lf 1646727) (lf 1026933971449659436) (lf 1646727) (lf 1646727)) (node (lf 11363716797751741530132) (lf 1022424878693253158) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14832853197) (lf 999920076709396548) (lf 14832853197) (lf 14832853197)) (lf 3440961)) (node (node (lf 14161207443) (lf 98964368916532) (lf 14161207443) (lf 14161207443)) (node (lf 21475229728) (lf 7231916387398939181068) (lf 21475229728) (lf 21475229728)) (lf 15638257865) (lf 3539325)) (node (node (lf 157232310468630) (lf 1035940072803582028) (lf 157232310468630) (lf 157232310468630)) (node (lf 13893198019) (lf 8117360107336654782484) (lf 13893198019) (lf 13893198019)) (lf 958547) (lf 98964502642693)) (node (node (lf 1400875) (lf 124807187382286) (lf 1400875) (lf 1400875)) (node (lf 712787) (lf 855780696961450016) (lf 712787) (lf 712787)) (lf 1711436585663037532) (lf 119855223881735))) (node (node (node (lf 1812062219) (lf 125351842578476) (lf 1812062219) (lf 1812062219)) (node (lf 11437512781245968695334) (lf 124809469362224) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 1826977) (lf 3424599)) (node (node (lf 963853893275631750) (lf 963870383332311094) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8412634141899923931268) (lf 7231799294908138962958) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 109412288176133264657432618) (lf 112159246352428)) (node (node (lf 88255274414891845003001860) (lf 981902374027870294) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100344827939107644646129676) (lf 855771900197208086) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1859795) (lf 100064014286855)) (node (node (lf 90673421184014633310388236) (lf 124809469132820) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7852499013) (lf 846773497975144484) (lf 7852499013) (lf 7852499013)) (lf 3227913) (lf 126452897923174)))) (node (node (node (node (lf 1597575) (lf 819754091852234796) (lf 1597575) (lf 1597575)) (node (lf 62125695688749) (lf 124807723647002) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061472918) (lf 7674728336952530599984) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326247)) (node (node (lf 1187857) (lf 918829989817319470) (lf 1187857) (lf 1187857)) (node (lf 12416639145) (lf 1022425980218163268) (lf 12416639145) (lf 12416639145)) (lf 57731139018789) (lf 3309929)) (node (node (lf 12416458905) (lf 918836587021303866) (lf 12416458905) (lf 12416458905)) (node (lf 5436416071) (lf 855780695753490446) (lf 5436416071) (lf 5436416071)) (lf 8389501005) (lf 810743599498428462)) (node (node (lf 100617059360931) (lf 1035953266943115364) (lf 100617059360931) (lf 100617059360931)) (node (lf 114912858267791) (lf 999907978994302998) (lf 114912858267791) (lf 114912858267791)) (lf 7986667575) (lf 963883579015348302))) (node (node (node (lf 188423) (lf 1026922976333217836) (lf 188423) (lf 188423)) (node (lf 3959840803) (lf 1022438072430329888) (lf 3959840803) (lf 3959840803)) (node (lf 122610245066955) (lf 122060556173404) (lf 122610245066955) (lf 122610245066955)) (lf 3277113)) (node (node (lf 11879456909) (lf 918833288486420532) (lf 11879456909) (lf 11879456909)) (node (lf 1126004372998078634) (lf 1022438076188426328) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 9076870068535266394310) (lf 3424627)) (node (node (lf 14832279693) (lf 102263038017594) (lf 14832279693) (lf 14832279693)) (node (lf 15638077641) (lf 7969669061156398088212) (lf 15638077641) (lf 15638077641)) (lf 16040911055) (lf 837768495663366196)) (node (node (lf 7046832169) (lf 1022425976460066828) (lf 7046832169) (lf 7046832169)) (node (lf 12396576851988690042896) (lf 990888681219162138) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1108019664322756792) (lf 117656804884566))) (node (node (node (lf 1253521) (lf 981902372551442476) (lf 1253521) (lf 1253521)) (node (lf 103916265447573) (lf 1044959919260631078) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967070935) (lf 999920076843614278) (lf 14967070935) (lf 14967070935)) (lf 3457347)) (node (node (lf 3556974613) (lf 837769594571014198) (lf 3556974613) (lf 3556974613)) (node (lf 13356277955) (lf 104466222252044) (lf 13356277955) (lf 13356277955)) (lf 1049465172316979368) (lf 3441023)) (node (node (lf 270361) (lf 8486466157483194499150) (lf 270361) (lf 270361)) (node (lf 14698504331) (lf 990896381559013396) (lf 14698504331) (lf 14698504331)) (lf 974899) (lf 837769595174993974)) (node (node (lf 3020251147) (lf 1022435872199081998) (lf 3020251147) (lf 3020251147)) (node (lf 14698602707) (lf 990895282852692000) (lf 14698602707) (lf 14698602707)) (lf 210015244730478) (lf 125352647884805))) (node (node (node (lf 909820592747806859) (lf 126452159529004) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 105015777091751) (lf 1022431476971077688) (lf 105015777091751) (lf 105015777091751)) (lf 1810593) (lf 3391835)) (node (node (lf 1677910037) (lf 981884782647132214) (lf 1677910037) (lf 1677910037)) (node (lf 1630279) (lf 999881590177972238) (lf 1630279) (lf 1630279)) (lf 1941675) (lf 125353251864620)) (node (node (lf 810740302977712260) (lf 1026938371106963542) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 121509793800333) (lf 7969714098252183502870) (lf 121509793800333) (lf 121509793800333)) (lf 2007157) (lf 1026922978548154426)) (node (node (lf 1433647) (lf 1022413882503069718) (lf 1433647) (lf 1433647)) (node (lf 12544308438262308438036) (lf 8117396144929766834212) (lf 12544308438262308438036) (lf 12544308438262308438036)) (lf 3178765) (lf 9060712560)))) (node (node (node (node (lf 7158066364012550996100) (lf 98964502642732) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583703057) (lf 15235530778) (lf 7583703057) (lf 7583703057)) (node (lf 1777879) (lf 7969930285327948841008) (lf 1777879) (lf 1777879)) (lf 3522861)) (node (node (lf 5435957263) (lf 963865985285799982) (lf 5435957263) (lf 5435957263)) (node (lf 1531963) (lf 124809469526084) (lf 1531963) (lf 1531963)) (lf 130307766132901) (lf 3457387)) (node (node (lf 3959644171) (lf 8486466146488078221370) (lf 3959644171) (lf 3959644171)) (node (lf 5973286981) (lf 122058542530574) (lf 5973286981) (lf 5973286981)) (lf 15906668748) (lf 918829990421299246)) (node (node (lf 6715398561535624495238) (lf 126452159610982) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092566125297862) (lf 999920073622388758) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577781975) (lf 113258758275150))) (node (node (node (lf 1237127) (lf 102263037575212) (lf 1237127) (lf 1237127)) (node (lf 12148170899) (lf 1022413883442593828) (lf 12148170899) (lf 12148170899)) (node (lf 1126020867820241098) (lf 990906279982235728) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3391803)) (node (node (lf 1204243) (lf 8412679166894570913844) (lf 1204243) (lf 1204243)) (node (lf 105015844192430) (lf 5903624713299868942348) (lf 105015844192430) (lf 105015844192430)) (lf 1908841) (lf 3187075)) (node (node (lf 120957017686156) (lf 963882477960216652) (lf 120957017686156) (lf 120957017686156)) (node (lf 6107537483) (lf 7674566191972782178324) (lf 6107537483) (lf 6107537483)) (lf 62129856913489) (lf 1026919680147488820)) (node (node (lf 12416524455) (lf 124809469067276) (lf 12416524455) (lf 12416524455)) (node (lf 12396716465226405969936) (lf 936856480001851418) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 1007675) (lf 1026940570868416602))) (node (node (node (lf 1646745) (lf 117656066375724) (lf 1646745) (lf 1646745)) (node (lf 9002857885867424759972) (lf 124807321878576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 122610177982670) (lf 3457359)) (node (node (lf 810731505810817156) (lf 918834387863830582) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 14161600707) (lf 999920072951300108) (lf 14161600707) (lf 14161600707)) (lf 893003) (lf 95666437472263)) (node (node (lf 2617548835) (lf 981897976786665550) (lf 2617548835) (lf 2617548835)) (node (lf 51132458688525) (lf 792716001010728982) (lf 51132458688525) (lf 51132458688525)) (lf 2007267) (lf 1035927976698888197)) (node (node (lf 11745452195) (lf 1022405086275698708) (lf 11745452195) (lf 11745452195)) (node (lf 14698569875) (lf 8117450185926272122912) (lf 14698569875) (lf 14698569875)) (lf 3293443) (lf 125353252077668))) (node (node (node (lf 13758472331) (lf 8456732716) (lf 13758472331) (lf 13758472331)) (node (lf 9076653869361651925158) (lf 15235268796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1712289) (lf 3539291)) (node (node (lf 2214797333) (lf 1026920778920919094) (lf 2214797333) (lf 2214797333)) (node (lf 56630687883331) (lf 891790796242763790) (lf 56630687883331) (lf 56630687883331)) (lf 1859787) (lf 7516553221)) (node (node (lf 1026919682362613892) (lf 117656200904790) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8707854109071898132620) (lf 846773497035620374) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 958565) (lf 102262903357447)) (node (node (lf 11142328842871013457934) (lf 1022424877619511318) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 12618104419557713788950) (lf 846773498109362214) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3326221) (lf 8926511228)))) (node (node (node (node (lf 303109) (lf 963870381587218476) (lf 303109) (lf 303109)) (node (lf 97318457376912) (lf 1022413883174158368) (lf 97318457376912) (lf 97318457376912)) (node (lf 1794139) (lf 999920075367219248) (lf 1794139) (lf 1794139)) (lf 3522863)) (node (node (lf 3288604689) (lf 1026916380874407982) (lf 3288604689) (lf 3288604689)) (node (lf 11585104749883086422042) (lf 1022438074980466758) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 9003056068993060733092) (lf 3408241)) (node (node (lf 50031738707979) (lf 8486484160886587736122) (lf 50031738707979) (lf 50031738707979)) (node (lf 7047159881) (lf 999907978457432078) (lf 7047159881) (lf 7047159881)) (lf 7584211023) (lf 1026916379263352839)) (node (node (lf 2751782949) (lf 1022395190134030348) (lf 2751782949) (lf 2751782949)) (node (lf 8781650092566125265038) (lf 882793492458504218) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2023641) (lf 113258758389838))) (node (node (node (lf 79791760605869320014184452) (lf 112158508154924) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550824083) (lf 1022431475628900388) (lf 12550824083) (lf 12550824083)) (node (lf 8389369947) (lf 122060556189788) (lf 8389369947) (lf 8389369947)) (lf 3522875)) (node (node (lf 10134659219) (lf 981883683135504436) (lf 10134659219) (lf 10134659219)) (node (lf 12819284142) (lf 7231844329804901122060) (lf 12819284142) (lf 12819284142)) (lf 62129454227529) (lf 3416479)) (node (node (lf 2214813719) (lf 981896877275037772) (lf 2214813719) (lf 2214813719)) (node (lf 13893214411) (lf 855780696156143636) (lf 13893214411) (lf 13893214411)) (lf 13577312605488510795824) (lf 98965107114036)) (node (node (lf 15637749925) (lf 1022405085873045518) (lf 15637749925) (lf 15637749925)) (node (lf 14027432137) (lf 990906273405468698) (lf 14027432137) (lf 14027432137)) (lf 1711436586065756268) (lf 119855089664007))) (node (node (node (lf 1006739467) (lf 119854284357676) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 1022435874480783408) (lf 1499191) (lf 1499191)) (lf 1827033) (lf 3244369)) (node (node (lf 5838921751) (lf 927841587118587958) (lf 5838921751) (lf 5838921751)) (node (lf 6778626117) (lf 7231790287708884205582) (lf 6778626117) (lf 6778626117)) (lf 909355) (lf 100064484048940)) (node (node (lf 1351717) (lf 1035941172315209806) (lf 1351717) (lf 1351717)) (node (lf 51132727140365) (lf 936831191234068502) (lf 51132727140365) (lf 51132727140365)) (lf 2023635) (lf 100064484622390)) (node (node (lf 12550758539) (lf 1022424877485293588) (lf 12550758539) (lf 12550758539)) (node (lf 7852499033) (lf 8560226086891635212320) (lf 7852499033) (lf 7852499033)) (lf 3547567) (lf 126452763689062))) (node (node (node (lf 5301985295) (lf 810743598894448686) (lf 5301985295) (lf 5301985295)) (node (lf 1515577) (lf 124809335242844) (lf 1515577) (lf 1515577)) (lf 811075) (lf 3375461)) (node (node (lf 5972959257) (lf 100063880544310) (lf 5972959257) (lf 5972959257)) (node (lf 118211393167559) (lf 6493974567954688507918) (lf 118211393167559) (lf 118211393167559)) (lf 1941613) (lf 8321859589)) (node (node (lf 56628003282983) (lf 1026940570264436826) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535523139599) (lf 8117360108436166410262) (lf 44535523139599) (lf 44535523139599)) (lf 2007221) (lf 102263037575175)) (node (node (lf 105015240155303) (lf 124809469149206) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609976631447) (lf 846777896827027504) (lf 122609976631447) (lf 122609976631447)) (lf 3277077) (lf 819750793317302316))))))
set_option maxRecDepth 524288 in
private def p20322 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12ba0b7c02702dd05de013817682e7009c0b94175804e05d2173c02905cd0b9601482e485d700a417542e980520ba2176c02905d90a9e2dd82a6855b16ec1564c7b8b6231ea24ec4830939128624184a0871700d41c54b558b622d52682c5b91a0919d601c86748ba7174c0014bff81460c3c1da406d810e01ac03684fc97ef2fdc108821310152fde451820d10e52e962b680c916ed0f4627c81df03ba15b41e883d3002d2dde27c84f700de33325b8cbf717fe098c5bb44a98a4612a21c5c0ab07162dc25cfc2d506092dc6036808896d314340b081e496ab16d42d9898a96a700ec204441b8b0a161c4b8410f8836043a570cb5515c20e045a94b0396062da40a28b9e96132e945b88145161134c623e85270b1a34c2699c1d31a5d34c60c184a89a5f14ac31ac5b10c6934b622187688c37186c0fa45bf8b6216fa30ac6a50c2934ae19c8c6a9a530ac401280270afe3212657cc65058917062d885c098eb074c63a4c2b8796109231ac5bf195e18d2612cc251855195e3528656984b123c6124ce18b6233842df461382c2184a693c57f1a4d184e2bc847b0a1a08340e4849303ca1a0c35a861284cf08a41408266991b32342aa4d27804a009c1188d268c331b2c30c4d27851a096a691c19f149d3476691803e8d67322c32146858d4a1a12253c523094d179e35985e7007d0ed61da8d1d007d349634186b50d8106660ff81988c031adc300410f883a016a059c10f01651ab635f86ad0aa9348e2f885e49a4316142c689028c531ad43144d1f8af21abe35a86af0aa9188e35f86228cd31acc33445f98d6e17e2103c2bb040d1ede0e68cb68cbb19742f8c6b90be102ce059805a8f6b1edc3da805a82cb00fc0b286070bc934762f386b30cbd182635986089a37319416141118222016a68cc1cd0539345e079810107ed326663585731931345614e8d110851344e1e782d7060532ce1a48cb29a2318fc32686769a07163c68146678d6a199a32cc67d0cb1343e352851b0d2d3436326863e8d1b1a9434646c9841a07da31ac6c90c6a172e2d985cb0a9e0a62685cc8b0d75342629e820b040d32de2db8cb6992f16dc08d8c690536139464b4cb988fa32e2683c0a90111341627b8567086d340e06f826a9a030be42534cff897214f267ec0df170d33ee10682c699f30cfc1b84cf7828207da62fc5bb18ba0ab462f823d047e33622f4c5e9007d31762dd84fb03ba077c62e462d8d6618b2318c67b0c6133d61e583f68d2f1a5c2734cf38b62161c2e64cd78b7615ac11e823f19ae10e2678c3e118791af62dd86bd086533be2dd8449086a10cc27d86bd8ad60aba2ecc5d90d7933b61d1853e998316d419b850f1981338e67186668cdb1b2c33645cf8b66173a675c5290b9d33a61638ce78d7a1afc32242218a3a325210ec22100a20872207c50f0b791026207855f081133962958c9499c71ad4367434786960d1c00b45bd8b6616f4670c61f19bf16cc2c285230b9512ae23e84aa99bb121429783010b2e12d22e3c5730b8d1a4e0dc81b3093519d62428489033117862f0869309cd17762ee86749907143c22085478b66151c2de86bb0bc219b43648c828a8f0ce429485b30a86151c2e48c890845336e35f866e99b30d3c66bc34d002d0d061a28341002d33562e48c89991219ba669c5070d92178434e8cd1842614f2667c68b0d9d33362438489002d332e2c385c88cab1a9432a4cc98d7a1afc34f4cc798c61a72662c507197614f430c86cb0d39330e1e4843d0845330636685d90cde1b242f086bb088216f42a38422997f14742e44cbd842614fa30fccaf0d91177e2ef861e8bb716cc2ed461b8c361a2e35a868a9977072410781f48d2b1a542734cb985f212aa2edc1c90bb517462e88ca903e9187627386730d4a1a5a2edc5d10da2176c30e820d03e932de1168298996b0f1c1fa4cb3879e10c22e4c5b30b9132c63368caf8d961aea656c6a50c3932ae2d981d303f61744654c61d0d4a1b4234dc0bf01ad18be01f862f0bd31a6c2f44ca7859e0c12652c2710529030e1e784328183030c060856c98b308cc1534be1846209e25efc59918b12f665ef8be1063a2f625efc31f06362f7a651c0250216016a650c15b02e1327e2bf825887270e4c16a8302993b0c841918370880300e40db805a87fb10041fe856c993700ec193805a8c0f1ae430343bf877e016a64cc4d70b89325e2a98426992b16cc2c485d09927323c2e28c918d76178431a86ab0532138c2aa4c8f89a613642aa8299191b1abc35a863899171b2c31a4c898bb21b3262dcc5b087131ce23d85790a1a31ca643c28105893216119825c8933120c24c4c838b6614a419c85c90a9a108a640c20d18ff1b54163864b8bbe192a150c11b054111562dc83cf08aa0d242184c7d8b720f3c22a8349087131ee2ba85110b7d0aa62dd82a8855716ec1554c798b6617342e7854309a216fa638c29b0a9231c263bc6cd0c6f1afc31b4c7584560a62639c161092931c614e84d90b7d31be2d9866d0cde17842ec86bb0d9a16f426885c898db139c36686958d7e1a52635c5b5079210fc2114c698b6a046c14e4c67841a14ac16185cb18cb190c631c6cb0d91170e28885c298c316242e64c5f886e15ac1564c5d886e316e1ea83d7002d31662428531032a12d262bc2d50611315602780550449) (ReplayFast.packedGroup 6 0x377e69284909bbb153c14c43b3812a024c5e443ad8142025c57f403d875a00f41d94ddb86362ab26ecca9d149a12945594dd784e203aa6eac5111ba715cc2df4dd18ac215ac2054dcf83a607da6e6c069010d319e1908c6682c7055c0b14dcb8406086e054821a9b9333cc44b4dc78a561722580c145160137160ec8d968a17142c6cd4dc3866e0d9a6e0c0df0b1e36ea6dbc239056a36da6dfc5870b9936f62c48d669b770a0411482689b7307246814db783b20aba6d2c28d1b491b1636986c50b9e173426885430b891ade08d86b69b6b357c4194db3847215b26d4c6770bba34343698da88ba314ac2e84db18a5e165c18084ae9b5f05842bc84929b5b08a43574dab89ca0a7a6d4c5cf0b9a137c2a7829e9b4f14ac2e74da58462327a6d1c5730b813686118828d04ad367e2c0856c9b3b142428888669b370b7c24a4d99856208cc6b88d7a9b2f0ac462c4d7b856235ea6cac2ef0819364e19c852d071136461e484248bbf177c2734d8f87a20ab26c6c5970ad9362e19f8d5b8a5e356a349c57d0d25362627084229a3315d468c4d8780d2005a6c2c5910969360e291858d0d9e3252450c52b114136061778388998b143c6624d7f81be0be41fc4d7d820603922c6c47d0b1a1aba6bdc233055131c62968c709af3077c1554d61896e12c2681c07f0a5a07da659c22d1a0523ee19c807f0a5a0e1a14dc22d053523b608480ea91cf0524302867691ab189c2aa45c3846609620cbc8e7032e170c2ac84490865170e0cb8d6111d9065e47f819711f6239c2e1844311aa23761a184348b87239c48085c30ae60f3c6598cc311ba235428784430b8a1aec6318cea98df041407248fb8892065e47f88ed079210fc4808c6f0d96161436688fb19d6065c46e4d778a1e35b666286889acb32c434448e79ada113c473890108a2237469a86cd0bb2359447f4d758686112c21b4d73846615b26b8c2ad03b20afa6b6cd6d11da10fc47f4d6d9ada24026b7c5dd0da617326b6c8ff1ada237422985c391ce170c6794d6d99d6170e30f85c29ad71b342ec85c49ad314242b885c49ac335844804d67879231ba6b2c5731abe209a661c34319851a4e2c886929ab70c041cb41978b220f246378d5b0b0e23d447384c50602065a6b1c2d305c935862be88ff11ea10fc6ad4d5f8a2216fa6aec57b0d5d31be2b9843f0d9631bc21186cd1ab9338e67183f69abb13742e44d5b8aee0f2436585090d9a171435d866d0846355626e85ce8d2713140cbc4af096613a429886931aaa065a6acc61f0b7d355e35d8c630b9d35560ad849a9aa70b3c1814d51827e0fda6a7c5bf1a160a6a6a6c1b9032d352e17f8c9885c7145417184989a9316cc11585c91a8f1ab43664d45820e03926a1c2b1055935060e082949a7f17943058184854f07641534d3d8c7e34da69dc22b0535323e2858c8e9a3314442e246cb99b617643654d1587720cfc1cb45c38b86209a680c50f0b89331665885c4811702ac0454cc3888e10c265dc1c3099d32ae1e48ca58672108a64cc409080e0f4c0724c93889e0f3c2184c8f85be124263ac0a9011531c60e48682873313cc1cc4c67859e0c1a630c0db01ba174c2eb4689866e1a225ffc03317fd316e2db8d148ba316cc2e84c2b8b62324a036c03500d91b2e2d88c988d7f083c66246b98b72316a26ac4d5191d1ade2d88c708d6b16cc63346b18b1634022edc52b0bb51aae2958caa854316dc15044a988fa12a2352c5b718e9129e23e84a6833300e40cc40b3838202ca351c5b318551a662db8d188b8716c42e14697820e3292348c52119751a3e2d98c608d1316d46614681815e089214ec5b70539124623d849081a300740684167803e059a0b1c01f02c501ce00d807280eb006c03a40e1805e0382040c02d0101061e0188186831300c40c441858062061217dc03305f517362d985cc8cfb1afc34045eb8d9617aa326c6cb0d11189e32686268c2f193430b46058c9a1812301c67d0c051a0e3528696859b1a94166467b8d4a1a8a312c6b50c49198e35a86628cc31ad434146418c821a42328c6410cc1193e32086508c4319ec347460d8cf61882305c67b0c19175635c85d48ba71adc2e945ed8d6e182a2aac6b10aa917ae355855489cf1a6427342cd8c9e0b3201fc5ed007d17962f5803e8bc7179401f45d78bc600fa001c5d7000517562ea80028c7f18fc3268d398daa172269bc11b0536154c2d9829d09ca153c26f85c90cdf1b3435f866f085133ae2d98cea853316dc14c429b8b6e0a6a14fc5b7053d17162d885c4885316d421444238b6a108a212c5b50849109e2da8426892711ec249449588f612525cfc03b173d341e01a8d069a2700ec6894cb38b7232ca349c4830d251a6e012869a994f00ec6534d358a52332a061c5b9018531662dd8c58872700ec1c94ca1836632820cbc039032d066e01c819a860f00ec183430980760c22182c03b06090c0e01d830298af00ec62b4171804e05c221ac5b9086910ce2dc8432855f16ec15744398b7210e2218c5b9086110de2dc843682bb12240ae408d806a023225ac4850969039e01b80e681d300dc07440ed806e03b2075c03701d5022e01a808a810f00d40434089806a022203cc02300f1035e01280d681cb00dc072449b8906126a24fc483093d12ce24284b28963121425844af890a)) (q (ReplayFast.packedGroup 6 0x12dc29e452783b231620c1c5270422060a035c08d00d60ab230dcdd701d6040c12c452d8a5a08340e4861a9dbf16246318c8b0b92137c65b4edd83ae063c0ae439386da2f7c1938d13072610da66cc4df0b9108de2b5823719b210e276dc4491db137be2908dee9db33b5c219843507ae0d3c00b4ed787aa0d3421843c18ace13f21dfc3c1077d34c62b584308c370ce42ef8d028307060c30d8d309dab14741098e789da708340e48b689da305840e68e269a1314c41b68195096e3422767c5bf0d76322c2c48cb709be38ea75ac6bb09be3ad262dc11b0b9e173426f84dd0a9a316a766cbdf06da3b2e193830299ff084467f4ec98b7e187e30f868e9d8f112462f4ec598f6187c6d34cc3879e330a761c52b04223b0663f85ce9d7f07241078c7b16d23af630b86c69a6312e46984ea184563872630c02f18c138662be8e189b1f16ec6c74c6d8b6631b26b5c5031ad535662818d5887fb0c841fe45e5834a1792125c10b0495378e07f8de29b0716cc6c143d18b760f4231fc5890c7d3a7e2818ea09bdf140c74f44db89b637ba35fc5210d7d07b607c81ec9b3f120c6cf46cb887e1b2a166c47f05991ac629286b081170e44045419f8206381a0b1c19f02c51836085860c9bff0a346ff4e398a4a38e26fcc0911bf106ee0dd81708767025c1d943ad81460eb26ebc1071bad36762818d9c8953161425444a78b0a129a0ccc1b503313abe0e08680814b02947574e498642392275dc32b1ca9329e1908ca69943009c650463f8c7e32da636c47d18da337a75bc2111d6d35ae6b58c949d4708dc7514d599ab2325275cc63d0bba109a75bc6b30d493ad664582989bdb134426c8dec9d67166425a411183820442758c1bb04493a461728e9105d13abe0348df70a66021a756c02f01ea179a755c05304493aa6276839c9d4f105c2044ea58a660e6a751c235002d35ce2dd8d729d43084c6af8cc9999214fa74fc2110a793a7619183049d3714840fb4e1788fa146c2f04d539336240c4538995164713141b64b1f96460fcc58f42a784720a9a678c5011c2d31466788b5098972c8c628838118952f9e0b08be687fb0ff46a944038806039a74cc10704e2039274bc5f11d010bee044808706fa07bc17d46218c42130a74ac30303660c1a749c05f012201d2748c515093519ae2f4866b08293a3e1a880749d1b168c2cf8e0e9d170df40444e89865a0ba2743c327060d367e1188d9e9d0b0b3c19082e49d0702741ad80749d03018403a4e7f836e0a5273ece0f01cd39ee19283029c0f02fc07342538066381a002c0050016016a125c0d70496094c2b641b38a5e12c20adc1b302b5172e0e685ca9cf316241408d1b0b9129ae16982ea83db02ec12180d083c7078c26c81ec8bcb00c418984a50bca182c0c443ff87fe031c0734a5394a60b045354e4f851a393a73bc093139939a629c8a2a9ccf275c07d8a2c9a47399c54c83151559290e7348d23148539d607f80f713c539ce139819a9ce302946e64e6f813239b603080729cd7028c04a89cc9cd306ac0d28a349ccf0c7418c8a909ccb026405089b09cc70dbc1754e6184a2393a4e1c031005a270a527ce6114d206845274e61835e06945224e5f9552397629c8a629cb70c3c2f14e4f89061224727448f891e289a4fcc033005e27e21c6c55d0ace1214243840d08160e341824173890612240df81729cb30f8c5164e57872237da72ac483090e0ba2310c6210bc9394e31b829886d709fc16142e786d60ca41734e51890612140238045099d393e0de81729c9b2a8455883f313fd392e241848500ae01542674e49859e0ba2723c1b703351a6e081869a82b7056c0b748798aea15c443c4d4d896a35342574e45894206fc24c4e438b4216942b64e418686111c21a4cd78ad6335a35cc4fb03ba077c35c4e3f879610a271ec0df172d05de0de81769c7735642e44e3988fa1ac2082c10501cd38de2b5842b18ba0aba658c5c51962329271acd5f19923342719c10701d5335e21c834f19ad38c61808597080d36ce2ca85bb1b6538be22780c29c5b12e428d8cd09987113c6614e2b8b9238a626f82989c4f084c0f24e258b2e12ba668c50719a10d5e1ab81e891ab379c11488d49c4714746f8454187421502359c6b305853886118856c9c3f084c1614e1d839a0a6267cc3b919f119f633e869e9c3708dc06982589c3314541b88379093202c426684cb00b5385e25c84909c2b157c2d74be18b2a0a345f04e13998e1722708c0e91c1f031c062856c8c9f005400980a7020a021c0c780e4830b06142eb437b89d213cc1ba437386f613b41b9460f847a077415645ed8142197c1d7837d1bed0bee252818705f6193c30741858bda06140f780868c1b094406b439f8b0212821ccc399073d08662f2860d043107f60fe821c9c1b07041114e0b8be601d2704c4e909e60dda703c3130bcd381602c8222990f321c6738e038a0638062ba85be9bff08c46f2436d8b3214c40ca84b086d30da41b684fc9bc302946f04dfd8a2a37ee2be849a84db09d4136856c9bf3017c0404df780d2029404445cb98c6322c2e54df58c8a190c31b8c630b9537ce2b4855d04f537c62db8def0d0618ec36885ca9bdf152c2a88ded8b9237ae63b82989bd306f40b84de784520a041224de58b2a09da6f1c31b01420ed26f0c06900f1) (q (ReplayFast.packedGroup 6 0x16bc0f2814d08be342252bc1cd0a0a240c68787b709ba18ec30a867b19d929562dc894d0a0a1fec3fb847b0916145c1e089650a3e0e8c19a8ee30a7d0d5e2dc8877129a229c10e852114ae26541ab85951b3e0f3c1eb82bd17c2039c20e80d5167d0d5e15c8a5506ad295e45385210b7215fc4a6847b09160b7c1ab859504620af452b8ef118090d5e0e685b712060ae43db8c0b06ae18ea70bc98b03063a144984d0f839a16dc48187b70c7618540f2815f059e266c23e8d0e8a6f07342db86450c8618dc70b87b71aa510f616f857708f60cdc21e85050d0a19543418c8f0a6e0d8a6d0c57f1b413c3610988769e17074c14e44918a1a1a1430a849103d21ace16c807106e5124628684908a271acc43b43578a2618541ab86829d0b3a1443b4f09857a3002729c3cf0ad9370e21e8dc29c530b0c714864509b2394a714c2c30c92191433d86371c5214f21e0c5330692114476c81d707813c1e0a082c69e0b16640ca827a9e07057c12d4f018a660e5a77fc3a30a751ace3598ea09ac31484656867b0d2235846684efd8b161aba77dccad0cf607d429e8d6182f2358233bc63b191632b432181f5058605e413f82768ce3074c10886b3053118761e4852103a616dc28281df0c3a152c2a885b70ce219dc3578d0d09c60a7a773c0e704f5077e21e81de9d7316dc08d861d887a0cdc30e4e85839a39161e4811b087a0cdc75c8c689c330ccc3414ced9dd2126e1aa853e873f0e7c676849a9b4b0ccc6b84d0982be334429f84b70742127c748832b08f133b619682e4993b14142808944990b0ee419f8376983f0db44cd4c1b88fa266a5a6c0af00f1187630e81de962b2e140a18b14961f307c60d83dd18291aa61e4833908511a1e28f8cec8cfb2c3c0a18b788c4f0764155460f886610d42b584fb0559109e1f48b4c819f033c33541df8792077a16bc5930815077e19b8426838f19f429e41838c1e071c465823305ae071c465857f0c1e060c21d8877133a077c4ca85010aee11ec3fd87f7114e14840e48ec7089a2d544c5894d07920b7c19b86830bc2199433f83ef092a032c0af8c84838f060c43b899d03be26542808577038d183e0c1899d03be265415885010aee21dc46581c7889a05840e38efc8307077c4ca8877133a1a1c31388cb0466060c16b821c8307265443b8627119608cc0c182d783b20ab212cce9901ca035412c4183932a21dc31388cb0afe08cc10985010aee229c29081c9030616546d2828d01a6035412b815f194209ec07384170b5e12dc249867d19a1060e45387fb0fee3b1c4c5857f046626544818183133612142c88d730d52183c1568d8f09de13d427d8d4d1c92327416b8cf906051aa64ca894d14d63862343c877133a077c4ca86270562232a313c2130a0215dc77d8161133616440e384951b5e0b6416f84b7129a188c481836d114e148476986110c2e186435486910a7e05e41d084b109d213cc1b846238502379c31182c2838f3bec4cd81610426140434386610c2e189c3508ed316d2379c45381c709be240c15a8d0885a30b441754e1985be10f460942698a4214f20efc2690fee1fec4ce88770426077c10e82a703b23b1c5aa898b07923a144658db384660ab2589c4c514cb1644258467396262f3c0a18b8283bf21dc3fd87f71d8e2d544c581df08b211344a683370792084c77382a7114e35c433986888a5b05ac00b41df8ff61fdc43b82131d8e262c1e48b550a0e15f42418ee7047216546d982a7055a363c45381c709de13d427d81df0a423bfc4a68e1908ce11dc0aa8a65010e14b41ce89649c33183c4c5857d090616ec09c8e190182391417083d89dff10f419b868914c21872773ce851a4208cc4654e198c1e1fec3fb81390276300c21e894d00ee034c06a8341002e0b8470c4e858af61082153c2b5054d35c628385210392299434145df828207dc53285de9a4335c41544269856209a25a4c03f0ca20eba210c903050208a416186470c4a16346f3899b02be0b3a134c99d10ee141c109857d1196120c134827f0502240c11c8db31b6e087445381c91a423ba40f2815f0486108422c8131169110862ca82130afa2ccc21083d71d0a1a6c06b827b083a05e42d784b70d7d3a16038813708ce11dc7208b4306be2532599cbaf168e1a6c0918b7f027e2f2a210c98b16aa072429085950a0e084c21e894d0a2a37ec25b84c519a21afc4cd869d02f2385c13d84210d362cca690c1c90a42165410986110c2a185c30c86490d521a440fb82c719a205e40a084b704f62ec42d7810907fd09a628382130afa0b0c32486470c8a1854656867b0c4a18a41348db7114e14840e4853f03ee33440f28d03074201ec25b815f12ca126c24f84e909da1454742839a84d315ec48182291bce057c167899b08fa348477382691316037c4bb8ef3889238ba167c57d098a1a4c24d849f06420b3c28a82e4967f302c59f83e11811188e31186449ddb3bcc77688748c430c74310410d821a035a77ecd9b12993bee28084b91c5a19f46d74ef987420dca326c64d0d393bde08480e69deb070c1124ef38426083445243c1878210c2778ca6b0ad93bbe05a82248d7b1af427d84349ddb08444064eeb82de126a774c50703d13b9e2da83c90d5939162508e4502dd3b966688ee38bc21a72770c17903e9375e08380e698b3) (ReplayFast.packedGroup 6 0x7d404b81a5075e197c2f3847f020203e41f646658ae6140c6b6465d806200b40fc45618002140c2b986531ad9156e2ad85610b5d194e00085730876110c21f806b040a192431dc6390c76193615a8cee8c93140c492889d1282076411c82b51b2e16fc43186c306ae19ec13f8de5032a056c4c2851b1c5a33444bf84b71bf90816035825f040a191e10885030b6216fc3618e4103de08744208da50869081629082110a061f0c3e385bf0d861b1c65686570cf6192c6f7853f05860b1c18e81b1014203f42f3865f075e01fc68181f909ca07442f2838880d701ac102860f0c773904487460f9c82183c46c884105620d5c14088ae8c73390444842058a062494478889d0b7e1b1c325886304260d5c1638281118215fc11982b10a4e09fc47882811182386c12c8b15040a080c5b8406b8a0607bc108852100d616fc36186c70cf6192c29f82c70742053423c841d082e0afc0758cef11a2247406f821d16f101ae290821103de140c49288f10f861f1c2df86c30d8e19ec3258def0a7e0b0c163831d0742028413f828105060a140a684790bce23042d1841d082e197c11982b11c3603a41d78b1506fa01aa317cd0b1abd188e0a28b26892b12542e0461d88860e8c61b459d8a0616fc363864b0d76322c361867b0c2a073410983571dd23a840f28e9f19a20b1c0d480fd013a1672305c58f18551676145831d0c5d150625b836c8a6f00e401d84b48a2708442908f0b1e0e373a273c15f02b9125e2df84958d761246645866d087e325a240c87b041a204a23fc2110a420fbc164443d98d610c610984e509ba0cf47748cd10a7e01d4210c31d1a390fbe0a0842309ca07da1f5c65d075d0f061588ec686af357c6738e1e838f0e8c74f41838756026429f84dd06c9047e00e802107dd033e28a849c80031fd43fc899d019e0d440c189310b6e0004465857b0456047c4c58cc312ee0f1c78688770a0e07340e388a71d4218ec31c8615023a3b440f2899b132a057c59182ce823f060c498800111962674067844d06ae21dc28381cd026a18ec30a867b1da20794774899502be01c408f41c7838e1a921abcf0d1339077e08d8d3a80032674067844d030624c42bf8f0d0002262c6618977078e21dc28381cd06ae0fac31d863919161854346864303ca3ba40af8071084226542bb83c103bd108628a8dfb0996131464284b70b3a169c329899a87d7141c786857f0f6e240c1e0c28d0b2a330c4bb844d1c82117c22883930b5e25944cd84b70a3e38e4326853c86af0734786857f0fea1fe41a888a706ae071c14c87b7044e240c720859508be16bc15e84b704ee06260bc86be800326740678f0d089a060c49888770a0e07340c481350c76185433d81e51dd2057c03880010aee265408fc5151bf6321425b89650a3e14f2000c3c9026a18ec64586430c7a177431c857f048211340ef825f039a1854774850703ca11341a882c3058e06a407e8099051618ac2f8860700ea000408f86a902ce259424a83b90921077e0e685070c2a07940af867b0b6e240c116858d0586266c13f8591059e265423d84e712ee105c2d784b70a8212420c4c8770fea1fe41a888a70312071e29081cd0a0e18ec6458615195a19ec32181e51dd2373c29f853d05860b1c0d480911d260c7407e8d1c831321dc09ac1cd18d1047623e8efc819f04d40c18931119608ac2bd894d0a0a1fd43fc81df0892262c067825f1e1a047445381891aa611f428d8877039a3ae20c4c495191e071c33f84df19160a8208ec3370af614142db81d30a423adc352861d050e18ec08e811f195a1a0c0fa847d08fe12040c480038c16000a067c94d0892262c19b83c90876060c498822b0af614143fa87f90b6e240c1408f0d0c4610841618e29035626543248647097e11ec16f86550cc61abc1b183eb07de163c1d580ce83bf060c49888cb129a14143fd87f7087a07bc0ef898b0b7214dc12f85951e1a19944ca8d531646146c28984b70b4e132c29e86a10d16194c1e0834908a2125c2188ed90ad63b72329c65312c9144e2be8595030624c446587fb0fee144c13f85af08be107420b8ed9002a08ec0c78ee68ccb12540e3851f0bc22592329ce3912ee0f3c2278c93173e101a30bc23b1db917861a48451086914de46581831262240c14088770426144a0efc18312622534465811b03be344469d4495896e12e460f443d8a0a229c0e982110a423adc35282810c76240c33d85950a7e0e8c4b28e45057a262c33b834908a234c20ebc1db03ae005a1abc27f051a19c41168902826b060c49885b71e1a0d5c234846f0892262c4a683370afe141443b81cd026a10f44ca8a5704be16541468d530b5e11f428d84b71dc910f643b81cd0b6e10f431d8c68826b0734282857f066e16dc2908135132a295c2ca828d0b5e12dc2628c1b1dc904d62908505066e10ec2db847b0aee0b7c21e81350bc218ec32481310cfe0a641618495044e09fc78141c78aee14140e38c8e826b141419b83c908f615dc16f843d0bc2199432983ef1b86032c038813489cf16dc11687b70b1e32321abcf0d129a385c2dc8183126221dc0e685050afe1fec3fb85b706ae07bc52a899514ae097c2ca828d0462367c6a983d508fa146c273833512ca114476c816b1db9139e4ca81cd0b6e3b9427385e10a6e12dc30b869d058e)))) (q (q (ReplayFast.packedGroup 6 0x15cc281849700d510f616d807307db174c2f743eb87d600042b9850300d616fc3618cad0d760a5c21e82bd07da37fc0e982110a423b8221ec00107d60a34118857f04be15cc281806b0b7e1b0c30a86bb09221f0c3e38863039a084c2ce81e50a36147c0af898512b2096c5ef8f0501aa034c18080e687d7000403585730a0616fc35d8c8b07d61edc21044318a723102210c49110c50fb6248889c87d7124447840cb863a032a0fac5950afe0a342d740cb813a0fac03a406b81961dec3bf806b08be00042818573106e084c6af83570d861b1c13f867b0c960b1c0fa892508a2245428f868719a2243c25b84e71ae907d62b98d5f0d7619b436185030d1210c2065c06b08be116400080cb03ea113c22885030ae616fc36186c10d8e1854656867b0c52192c1f68db71dda0b0c163827f01fa10f421085210cba1a440e48def1d3e068c0fb81e9063a0284749801b1a39108644988910a3e35d42108cd0887b21044068d751bde108625b84e687db0fb40ec85f508420b0c13f843d09c2147c66884b709ce35d4457828111b1139e2ac8e1489c3238414088b4887b20ac14088168843084c41588591b82205a1f6ceed043a0afc1638bab167e35ec34d813f16f107d6065806b08ce116400085030ae616c4210843f07921b2c0fa85c50c8a1a7c29386c30d821aec30a86630cda047c6558c6b09ca1374270833d087a07641f684530bea139c2ef821303d2334474f809900ea0c741f545df9056216440b858f1b59139e16282c7179e084c332828110550fb6281884d0f3a084c1ab83ed058d108628187c30f8e218c1098d5f06ae1b0c3638615195a19ec32582c701fa108432485210d2207246f78e9f034607dc0f4831d012e3474749442181fa357c361867b0c2a09fc10987c70f86140c4788673050615fc11982b104ae057c71381e309be073c04c807519a2108474f4205863a179a065c06b08c6119c22c80010a0615cc22185c50d861aec65686570cf619b434480cb09ce11446db81c7043a1a1c5e58baf109a081444944e78a061714363864b0d8632b44318213058e36dc431821d113a2ebc102c521039233da065c5030b8a1b1c32586c30cf6195c0658451038e1a1c16188e10f361e7c1408c5f056222d20e3c213109a147c1d18335070e2f6c0a08bbe8197140c2e286c30cf623c4431821306ae1a1c33989590afe08cc1588453184e186c4b580df170501ae00085030ae6194c2e286c30cf6032c0e38925040a243c223806b0c8e18ea035c9250a061714361867b040a243c223806a840b20dc1098687122a0d242248434838f032c0008573038e139c102864d0892191c31c44e7838e032c00085730ca6139c224860e89cf218c1ab86730426140c2e286c70c961b0c31884e6840b250422682050c91071e06580010ae6194c0e38db70a061714361867b0cee1a1c363864b0b62087433f8449086a2ebc19983491126213416385210392177a33fc5030b8a1b0c33d86150b6222744318521039214fc0f483551ae119de1098eed0c9a218a0e3c0010ae6071a2b0c82b086638bc1eb80ed1c7a21620e3c5030b8a1b1c32586c10c521b0c2b084e70c620b0c3398449086a10cc717834907ae03b433b82811056238428f81c68cef22a471e88ba8ce723c414088c08c6307642fac2331a85139e65686150a0616c410e85f50586139c14088f11056220422481c90a4210d45308e1889cf205c43f874911821d3434881c908921ae40bc8e2719ae139c76c45f58a0615fc11982b10586300c13f844904ae2274431815f0bd7072471345618426218c383882b0e1611247638e2f0cca370442c40cb800215cc28186530b8a1b1c32580cb106e084c1ab82c71aca1dfc2b985030b8a1b0433183c9023e1aec33686c3086331ac1f6c0fd042619ec30a84e503d210c471340cb81960fb43298527800215cc28185c50d82198c1e4811f0d7619b46db8d65087a31aa23fc31d075d10f627286c70c961b0c33d86150a061cac4068eed06ae07a40f282c701fa10c604c81a908610da631885f484b30c5c33541fd9806309c0fe82ac819700042b985030ca61714363864b0d7619b4361867b0ac2032c12c877f11a20b0c16382850506149c41b4259819615841f680010ae6140c32985c50d8e192c35d866d0d8619ec16182c701fa09641438281105611fc3b3843c84b315cc28185c50d8e192c16182c701fa053413f86bb0cda1b0c33d825906d20ac43a588a90506149e21e847f8a7e1374635443d8ae6140c2e286c10cc60f2408f86bb0cda1b0c33d8615014210f21b4c369089a30ba1b4c891115e07646d94259901a21043328817089a15fc11985271806386c10182590ce5032e2b083ed000215cc28186530b8a084c23f883707921aec36086250ae616c42dd8677101a210441581d9089a0a046f38c870452091c0af814d0b1a032c43884850a620b3c435847b0bd6163c42c841708f20da409b46778d7619b43328841089a30b41dc8d2b109911fe10988370a720e8410985610002194c23f8841105611341408c87029a11e42d385ab184511fe109866508fd19c62c884ae8ccb0ac440b447f9a4208cc40b43ed8002194c33281f58ae6140c2e286c3195a1b0433186bb0cda1b1c32582110a4219ec6f7853f1b22197418e83c9023e32ac63584e503ee) (ReplayFast.packedGroup 6 0x3942c98e0e82230cac014803501520442339cd1d1cdd18be31787b68ccb0cdc34146638aee366a296c5b90a59142e2bb850a8923161424844218ae6108232ac577191d194e2818c9c8c9b14346d741858062061217dc1a505f5192602b804f078508be229822e8c8f1414343463d8c6e336c31e453b8a3a14ea322c505107d18fe1d3838284d700c4017826a8c7b36ac214463b81be25a231ccd3718ee316a30ecd0d0daa18f42ee83cb0b921374214461b89f60822307c0a30bc50cb6116832c8c17314461f4345841e36e21a0c077068a0dda170c51506820b8400b4103820603a2170c2e106e1160603f8d92830716040c145df9bda38ea2cec1c9041e079a296c4850a59165e2988e248aa3002c2a8458d888613822b0c51d1ab1047e08f80ec8aab140c2e245518086035a296c3cf1b19149e0e6863e89c7383c07644e18a3a35aa26dc6a31912332a26ac51d1995125e650827a892b14a42e444918a4612aa225c1cd0a2234ba223c5010d0510f605380888843110c68043eb8b9618420eac5290469060e0ea818284bb009c012825c87530c042cb852f1a990e7e2918c6c872719f45e34385841a36e21b4ccd50d110d9e1e48365823636a4212436399b63622134c5b304d10cb66f68ece853b141c65e429b8a3a140c71d4269848a15543578d0d0d9e38aa122c4e309b508de15882a6846b144471d4227865a395210bc0531c0907fe31b85b7045607fc35641d78686112c6ba8d0507aa0f5c0eb84fc842b084413441fd8422148429f41d58052009c25041838a5a0e7a08fc3d71ae904761a1837680d7042c06b400180d6047446481fd125e00042b988751abe342c750411d800215cc03581fd125e075408e8cc312ea0f1c08f890110ea357c3618cad0d1a21d40e68cc312ea111c72085e108be258c0fa84b71c7226641c988a51dda340a08fc5b1045a163c26a8c910b7d047649785731296110c2e086c30d76322c221811d1202112443a81cd0a1e16c40ff8e2f0bc2258c19a8c710d062294292811f133104762bf85b90fe21fcc0c189750b26113c1e78439023a13dc2b64183845a15cc0c141fd83aa01ac00087f10fe615cc2d88ec708920ac42f08e2f10ea23244b189751abe0f1c36186c1195a08546db88a51dda36e20eac06b000215cc4c4843f0b821aec0ea8491125d0756000857300d6262421f821711921704363864b0d86185436081d512960f242d8844d044e08e46db81fc845f0ee423c41fd90ea144446488a51dda08740e481e5058607f41218b32844f085443a421780d600044c4843f0ae6085c24a892e842f085c000806b03aa252c4c4843f056211341538eed043a300a10bc06b0002262421f85731202366449785c10d76322c3db887483ab000403581d51311085631289010452379c2c6815f02c22664167899283ab15cc21f8d7682cb164c2bf823307a217d208ec235046d045e751856c80e715cc2d881d480d7059422480010ae6140c03585bf0d8e192c35d8c8b0d8632b43608513042a097c0398e2f0bc2045c08e8ea10e8e1d2c45a851f0b3904762b985b1102e203442c822b023e0f1c08e887083ab0f1c08e411f9d9a0e4c76b41178a0616fc35d8c8b0d8e192c3618cad0a26075408b825f03fe1a3430a8241023e0734109836483ff138c2a8829883ab140c2df86bb19161b0c3468d4f0d3234ec2a88817023f11247798841101a21642f08e41109a117c1c981f510e212dc3584113896e07d2039c21500d600042b985030b7e1aec64586c70c961b0c656851302ca112436086250cf6195c32a86850886089c08b8113023e178403982131d421a1c45a407380e608ac11788b5066a07fa039c29909be13940ea81ff042e01cc00e801f0491085e27284df006600b43ce83a3070907fe3a3874b042e22d20e3c3490869047e0b2844900d600042b985030b7e1aec64586c70c961b0c6568513042a089c7178d050226045c22185950b721b04331867b0c2a195434282971a4e15fc118828d0ada0f1408f829b038e084c0f482c700e2053409f813701aa381c5f0827b16fe07fc15e41c784620004693844302ca11242b985030b7e1b0c33d86570d0a203438582451db6119c2318451038e1a1c426429b846213940e681d5101a1c243858245042e3b6c228884c844f00042b9850300d616fc35d8c8b0d8619ec3428d4f0d320a7469d822709be0a6c40b421787461a1c10b83628537349c406870b048a3b6c22f845103ea213425b8efe848b3b740af816b1b3621aa10ac06b000215cc28185bf0d76322c0b284490d82085412281171c5e0d9c14d87b71d4222a21b3c0010ae6140c03585bf0d8e192c35d8c8b0d86185436082410536073410987b706cb0d5c0f48e27058e06a40a7815105b70a2c1b48074853715cc2d8882b10b208b465b83c70b1e138c357424585361a64415421582ca1124000844300d60a5c15d81650ae6140c2df86c70c961aec645821504261a641638c0b027e315471780eb170d08560008443052e0aec2b0846308a218744264183878e182a0b2c3eb000215cc281806b0b7e1aec645849711823a84210407382ca0b0c163853f03060a1c14483a900e5059610a821706c60ea429c8c8f02ca0a24039c5e70bae17cc2e9807305b60d9a0b2c2c5048a053c0b2436386c610f41b244978002)) (q (ReplayFast.packedGroup 6 0xc2c18d830f07f62a4a057c00514da11dc51389bb13b6272423b860f144d020e1218175147900160028a2714f2020c0958a9508e60f845494005941e02bc4d68083000a17c473785ad12562962057c9bd144e283c46c80831cae2a5a041c01d015e291c01880b5083229640d085fb144e03dc10c81ef03e2272473885fb015e291c20c8a59034200c4041801d135a16b4339421995222de404182190b5a29e44d684f709d620346f088a691b305044e445fb8832296400280b50be217ec4d68129152a0f8450045fb8b5a39b450745ad890612240f08b32883317ec2d68419144d16b62d688a79392183e0a08a0e8bf716b44e48a79141e049c0a08a268b5b07046e58a82883329e44d68005016a17c40958a0f152a247c74040b59522025c04e80a1139226b446c8a26800b0014057c94b04de2a0a041c5ad15210016523800513ee03bc58a8031003a020c3078a58810700144fb8a531505001652b85fb020e2a0c504808314b202bc05a89ad000a272410180870022039205ac0831d5e2962002c5fb150628240418a59000a0c2c0838a57148e00c400e809101d6106454980fb167d001605781c1000902be242848700a602a405a80af13922a444d68df906fa0e044a04083820e295c5238031003a13c427c8485090e082c0d08a99041203ac0728011156a229c0298083014e02ac1828a2715222a3c07b8e5a914f295c08384f909e2082c54c820901d603940088ab5148e0684018801d114e289c07b89630bc5229e0838a5709f213c41058a9904120394008808901d62ad452381a1006200742ae8453114e2a4c64c80fb071e178c18d8a90914f114c27884f708e6229a55ac55d011e028c04f80891522289c1c8838f08e6326254cca99011e026c04a89ad1b9a27224b1c96315692a66523801d0b522a644b18b71146d28260838a57148e00c400e81ef141229640d081f1139203940088087011e029c0558a27152203dc2f185ad8636348c2d68a92941307bc0e08a47003a16a450485ab04462a64549808f01f628da5bcc53915692dc607d85ab15252cfe58a85e294af295c1388a82966737a451e4b15834a2ad62d48a9894c328f40dd8a5894af291c018801d0aba15a44fb827d01de294c52c81a10c1f2a5c3078a2714ab04fc507460f88c211945498a910636183a529c1c114a6372c4e44a538286289c526c467152d28de01881a50bc5282624184850616258c65d8a9892c70c2c4b1831307f70fec5474a0188ea2a4a4edca83040608724ecc2031b9926f60938a7891b313dc27588d91bc126ee1608a589337024c04f89c493331474291886c932b265409f8141137526564f58145137d264e4658ef48337121424481b90335262627c8569057e0aba4c2c05700b20a524bbc977153525d64ba8a2892ff25fc18f831d154d25fe6ed8ab285cf120c24382e692ef2ab42528a4a92eb28742528a3292d70d4417549658912120c0b8496386320c7c5494959949a0f8c4ec48938216224a4a5c4850912391a4a0c305151d24c624184891bd124be4d689b307c62682495c1c11ddd123e2478a329253082415f492587c6276a002c107000a3a6248fc9ad06be2a4248eca01027e286248bc9a3143e078450d4915940e28241608a02922327a44de8143140524260d481ad146d0fee242848707f60c1a481c3291ca924062ae8569090a122413c81991be5123e2478a1a91e302fc0348ccc91c3397455a48d982520dc2468c1b90ce9232e241848500a6014426748c98a3638d2460ca53144506ee2418489037522ee72f8ab4916b28cc7348a1e915f13dc24184eb090e0ca4454c37705d519ce51389ad141e026407b8672914f0fec1cb48a58a06151a44ec4e91d51224e12782949123314c5938381189d22062c3823490ff164426284b28d930724364487b8b12099a207c573081d1e563cb8795002d103e3c1840f0fb121de22485e089bf0cec21441f9817e35f20f9c1f909be07ca258c52b096118762c3861c90eb35e4043429f8796187431e829f0d9a3362438ccdf199e12a2431c323060d21662a485be8a4b162c29241178afe16e427b834f022d09a61e3858704d121360c98eb283070f541eb84ed030520de1e48d5c888f11ec2234635839a12c631a84b10a9237aa258c5c90a8618d216ac5030b7d08f625a84b105aa3b2a0eec23d03ba0aba292c525197120c62dc8e528bbf37b42ef8eb50b7d205e2bf8027004a096a0c1c34f0686060a286c47b0a191fce2848ddf0fe52036406837090271424385480d82660dd23e3c7c70ca91fe62248c928fe710fc6b447c79a4a10823e1c0a3013a07a2286c50d18e11e7628e8cd28d8b10fc63585dd0d891e6e2e785cd09be37723bfc6d11b4d17462c385d08ef730945f847678b6608b46468cb68e9b1474343474b8b0e359a3a3c5851acd1cae1078e9a8e170f2421f8cb0865b16241964439869210e2248c03300621242384c3cb023610a235cc92b0cdb19b448b80010b0e1ae428e89288d7315cc11a88308cdb19b44848cc3123e000436586cd0cfa24a2336c4210d7619b435c8689123d1b1e1cb86bf864a0c1a35cc4210d76318c35c89110892115448b8cf300011ae667580008d63084432346ad8b2616ba351c2131d811a2e10986468d0f173c33fc6cb0d9919f628e85ce85ff0bfc1cc467781d6) (q (ReplayFast.packedGroup 6 0xc1a129c25300090c1e00282e7136226bc1db83810a72267c4d380a90382089217dc27300be03fc13f800505ce120c24382eb06de39940cc85e3007e17c432883af13623a045084199803a007c00d8199134109ce0f6808113f109567318e6480bb00142418e4900be001408882e7155a028407f897f0906121c552803304aa26e400d85e3007e17c43288e5505d6014c1a880751d260ebc02e8e8b13a50956002811104a7120c2438e62817702ec0024243890612142674199934a39844d440af806e02ba088c0050906121c7448005120604420c2c09f0132269a0bac0ff01e227ea088c05f000a25fc0cc896502ea03841298111139e27040c280ff003e06ac01f8651139a066424184871caa014c19082eb06a20edc1d782250485044610c8111000a066402f8143141a27a434b82711b320aea129c17513a6044450c42438a7227141c08a5a83db00cc0188a4882eb000400281991caa017c05d848502ea090c4cb8eab03da120c242898f0fba25fc4378de104260d445348a5f14ba296c26080ff0142094c2f64243800a39540ba80531a0a06642418485044a090c4bc8865131a084c21f8a62848715c40028e5500a6066410c80bb02ea0894682827f12ca1214121885d06ae2602121c57100be204c21f87f315522abc54f8a4114c6238407f801f03562ffa0baccdf0d9a17640ba8483036f36746e9417580be053423c8219000a337c368867b0d0a00d472a8057005225fc27b85670ad213ac2448487036e05d41bb8341002e090c06980c91bee114c0fa80ea8487090c4638e2d1029090e2bc8c7319e221ca0bac175000906de02f8cdf0da21a34248867b0a4600140cc8e5500a602ec24189910f9e21a41128cd1042612f452f8a5d14b603fc05084a50cd629141f9894b04e627ba0ccc0591ca9061601980bb1395058e07e8a708223050402f40f9833a19d452140e1814239da02fc00501c2017c07c84f109ee120c72a8e49065222bc6fb8467072d03e623780e080bf038402f846713a1038602f80050906121c4df8e89120628cc0708a1b0356007c01a8029090a1224515831d01f23aec5168111143e22d40cc80a3030a182475689eb017e3334034891702c606dc7394163943a058c120869a830b028c32f8483090e25ac1db41119d7615742ab85af01f200d42438489005228ac088809d134601a400b80bf13d63aec51680e114360c1450e8157015228cc18e81c119460c8451483f305f504460708a1b060a28740ab80a901f23aec5168a3314560c740d5801f006a00a424484870222268c0348017017e27ac07a818504c6289451082031c19044650e8031140628cc515831d143606ac00f8483090e018408885e30be23a3c17541119d7628b408080f5144227ac34d824f144503e65198a2b063a275c12a89a3013a090c18380f901f628840888a2c860f038450d8305143a00c451981ab003e120c24385e30be2280c4b58e80848728ac12a89a3013a28cc18e80e1143606ac00f88b5122e1bec4d189d7140639b42f985e701f6090a12ac48709060bac1b78ebb145e275c1f08a2c84873aec51641998aba155c20885ae81c324c418540b9838a328a059c25502e5017e002848500be0df465380b31caa0ca423380b8816712141be8ca714520e04070405f800a120c02f80b31c9228a2059c0051206001405d80b3024e29ea059c30702e9017e002805f01c2240c0598121024a07b2059c22712062ab418982ef150a278427b84f100f60e6c2b484850912155c192819912ee02cc53781bb147e096c12188b0816712143c989e10052120c24380b306562a9c17583e1089a2aa2192c01d155a00b403d8a5d1cd606bc75d8aa701f6179c2f98483090e0f841758aa906a20dbc74989b086173aec10cc55d0aae16ba10bc483090a32ea070c90314550206139894a80bf001418780e1043228bc11383a1012e120c2438e5505d60d441b789a300be01d42f785f70bf2194404083b103de085c45a421981c200141d08483090e08641758307889a07b210cc129024e29fa070c3a1000a10ec0708a0303da04844ea8e5506560f8450941ed89ee120c2758487115105d6241848705d50386241848712d60c3c04b8067075e196c2fc808103de0e8427c85691d76038415682bd14ed038621d84f7090613ac24388a9024e28b41f0812d13ad02ee2418e4881732aac1c08aa0800b001422f8a96800b00142318a96800b283c5268a27017200144ef8025017502e652680b9144e2a440508a93063603fc54a800513be26b448f806100ea29542f989f70cd2067c1f8841481a324fc08d890c817729540a089f7139200dc47840b988b22a5a05ac0351b0d02be05f8ccc810712142438862800b020c0028a6d035a06a45304083815e001453680f9017627dc05c808301a202d40704083800a29b424184890482020a070c0b9005e2a440028a6d01f2007424284870bfa17fc30085e90616348c1878a8f060e0fc4070825f04c6066c52340bb843217fc0028a6d01f2120c24481ed147a283c05d80d1048205d20f6c2190bfe001453681ed141d086605780b504310c160da82010ce908660578a910432001453680f9003a15742ab85e900662a3c1828325064e16ba182c01d015e2a4410c800514da03e42f4802d139200cc5478485090e0c141ca8a968433) (ReplayFast.packedGroup 6 0xc4e18382170ea215cc2b04307842e349c183873106261b3433e4313842e0c2e2ec8e02860f0c1c36685d908410c1e33e821685d71aec139cc630cf9089e00382eb0e2e1c5421086bb18c609cc386800708421aec64582268607085c39685730b190bae10b850303a60bac696821708421aec63186c30cf615cc28185bd197e19b42c3876d042237bc32384b71b621daa175c2170a06074c3b44273800e085c1108d270e21074e0e984b084d3318c6d341b58eaa1b7c0da872c84ab15cc38542279d421b6210bc0070e4614ac6ab82170eb6349c39e8c7b0df1085e00387230a5616242b982350df108062b98e3a833308a40cc41b585be110c12a4007840206d46938007042e15dc2b9875f044e1dd411987eb102e09fc17d4227836a001c693875f0a4e3b7c28e869d04e61f2a10bc20104d206d41198217036a349c003875f0eea089c29342698402085c0da857f000e0bac2c48d290eea07341228527045a1d9c291826907921f7c3d5852d0f790bee1098d1b04410bae0da8d270ebd085e0da8d271abe1aec10b82eb0c621d3a175cc8b18c61e6c00342179abe1aec6318216840306d40038d270dbe1c042b9832d0c621b8a0dac201036a1c02173cd1b0b9d094e25b829e836b06d41008253087635a435d8c63000e19f437c4253836a080412982e705d6001c36e86f90972380c37986bb06da318c11086de85cf14242bb80070f8e16fc361867b004600a417342eb8a1215dc0038023005212dc3e385bf0d8619ec173c6e506e60e8429d86f8853f147429e42538e02080612981b502c20a7c1008dd50fd508060b08577000e1b0c36086bb0d0a1894631864d1bce12dc100429f8092009401380290096084c1128be916760fa41f18bed08d22faa129c741036a1cf42bb8d5f0d76318c361867b000e14747168e3504421cec25b836d0e5906d60038027005206d439a857d093e1d0439e84b70dba15cc28e8e34836b06d4377857b000e009c014857d093e128426284ff0de61c044cc85851c7506d60038027005206d414f869d18c60b9c2be849f098a1f7c2c2825285cf06d43e8429f836a1f44139c007004e00a42be849f0fd612dc12e41b5804e00a463d86c30cf606d42be84a10a2a09ca0dacc7b0d76318c361867b000e1f2c76a825d0eaa12dc0da4273800e009c014851704e615f424f8443096e09743c14273800e009c01485170afa127c26284b7081e097628e8cd084ab34646928c7284a7001c2e482278a3a1faa10dc51d19a2331c11042178d1e001a100c75b06da337c3ec41b586da337c3e4419988f6347a094c5030b8d04460a28b72809b2e745808b66800f04a43a4857b004a008c3fb85b10e0e06643eb847b02c2001c3e28449027a38bc3d882b3078e36dc3b2858f11a9001e38381610a2215ec21f85c50d861a14639864d0cc61e3425b80250046001c0138029009a11341b98b3d02220ee41f185310b2212bc5f98417060506663a487070af6009c014857d093e1fc425b84c511921f92094cd270eca1fdc2b987070c5e34a43be412585f232d2088c7f109721f92070c59b0afe08c441840c98afe08c412e40938156024a05dc1b9064e12b426740b5840206d410d409386460e3c1e1408b988a0e04621405f807e017c04589eb024e27ca045c05f011600fc090812d1445022e02f803f0ace15a4064808f016a159c2b480c90116017c049809708e60382049c08f024e271a045c05f012602ec0938129011629f2070c1451421022e002808b07ba279205dc03f016b2654501409380be159c2b480c9011d0246516808b13ad023e0118489090e02d2045c3e30009020e2ae85670116103202fc05f007e020c047847308ba28c2047c09d007e11d4515408380be027401f855d0ace020c206840b08a604442338a2a8107017c04d8091007e0014041808f01c202ec04989eb08da0f744fe40bb800a121451689cf14be119423680bb060a39345578dd906c224d2070c00505b213dc275846b06f1024e04d8091007e0014241848508ee26fc50f8a2901760c141f98975126a0b7c4b6408f80be027401f8a2b011e116c555408f954e00141ee8aa88107017c048809d090a121c0418309139a0e54555408b86460e3202fc05f000a00fc4d182d9136e1184497405f936e00fc4d18005024a26d41ee8461136500fe02f8099007e024c4cf8e651356080c04589b680bf028402f803f01c2023c4ec8a8480bf017c01f80bb1256086202fc09300be11744e84185871e04420b8c589045a0a7a02fc069007e017c6834111890a121c74e405f80d20e4402f40878406021a02fc03f011e017a05dc32f042d017e0438203151500fe04f899b030a028452e8e5714cd00160028ebb000a089c01f80bb034a086402f8111007e02ec0d58219129609bc7278a3a822304444f6813f140904460408a4f010206ec52140bb807e067410c8483091205c4521894b04de2a3201fc00502220b9c4bf805f0906121c01f8aa7156602847318e5505d626cc029805906a2284c74085f70ca20edc29c822514bd017674b85e2807f0014241848712d6001408882e700be120c243825502220014173897f0432017405d82fb04e6017c07f827f04a6066418385e3007e17c43288e8105ce3954508805300b20edc29c8225140d0c1e139805f01fe09fc0cc803f0ca2))))) (q (q (q (ReplayFast.packedGroup 6 0x13dc1b84103817e040a07dc02f01f5170e2368b608b3b16742e185390b8b2e0409f8bb08767084c10887fc813f140c28386448137027c04d40fb806603ea04fc09f0765026e1d980a301362b022e1cbc5027e2e622d6c48f122e0a522bcc579035206c45fa459d978204fc5c9458d95ea050c5ad43ad813e0eb2271c4e30759160e09f8bb489c7028c271457997de06ac61144e98c0e059a252c4e9094a050409f8ad8894b2cac0a28adc809b0134252456584c60a2a29dc57f052216ba1d9c3b30132028456443b3957a02745e443ad87660eb4588453782a6055402d452d8a06141c382451b8422200a28bc5310a6d03be07b80ee89d32b6c59881431651138e04a8b06861f0c3c62644e182862d7a0f0c1e10529137e0a18b2481f700b457440ef81f603bc5b744cf81e203fc59744b18426084436d44af9d1a039a256c57d09310dd627584f706e908160d88204879b161c1e644a596b22e740a18af2809b01340a0813f15c904462508111027e2bba250cba702222c2a14cc1cd0a22216414c422b8afe12142cc8e2082e3046c0b8421f845615d410f449d8a622c4a1fbcd17058a03c407f83f6822305040884345995a0d1224dcaf11736050c5ab449198ee332a239c3c70b1e35fa236c0d9161204fc0a18afa88cb2f541b08ac088c316242c2858711c90ef61de8abb01422ada1dec09d01322cda1ddc3bd0776016a22dcb6302862bf214ac86910d6118442d845b105e0a546de882288c321a42b9886b1de621dc42888470b0e14a46ce8e3a88b721a44338d9d10d6116c428845d8b0e1474100445b90d2219c22d86cd0bb218dc6ce86b70b8e216c21d8e2e88b719f4435429590d619fc14a444b84560a6208bc34d022d0a566d38db7100d013e0278294883314740e682130b960fac6f8869d093507160df81c501c90936291851d114105be126816e881f141433d849b0d051016657868e8803084c106888c87ff120c2be856c87f708c412b43eb839a147410983eb1dd1029672480a487db16d433243d18b3e0922057c507015d07ae1e881eb000216142918573046a0c4c37b43d18fd21bfc1e881ea803f084c00d801f03c50f46109801b003e0f44368861503c50f4666f87f4879b037c6718c9484cb186c752424981820432039c667078e01cc13283f883d71f7412487390de2144400d801f1baa1b0c30a81eb039a072435c86310e4109262b986f10a22006c00f801d18f61b0c36086150c4a07ac12481cd039208a435c87211b6e1d5a0f3c1c903cd02be00d801f0b39001e00380ae822f001c08b43c1800e0f02170c00705c1075e00381d682cb001c0b243bf800e3b6a1d8c007077d0e6e0038ed8872f001c7634391800e3a8a1c7c0071c6d0e360038d8e8707001c1e84381800e2e921bdc00716ed043e003810e86e7001c62e436f800e317a1a3c007068d0d2e0038ccc8657001c2004325800e326a00bc007002d016e003805a864714946678d348643159c2af85650ab2138a189cd5705a909de2da88368487140413b4029874600a211ec32f048502a6279823c804b0d2c01240878152021a185c3cd09bd0c0e2bf85c285bf15fc6b942dd8afe386a12bc57f04ad0b3e2c38d5084ef146c67f426d8a3e18fa12dc5071c4d089e1ad804a8447176431b822b1c02136414c421f8b0e177a10bc27d04ee031c6eb41db82822bb20dac4e909da0e6a0c3cac317b60d6c5eb40eb971e0e045c940a5877234541cc80a51c1103962bf825a819f041c1ff826d01ca03ac2028e0e819b00144d5835b1509032632c86a6800700c4001818680bb006c02e408b8b2a16ba025c0991d010126591869280530cd428f8382804f141c2f5402583b602140374007800e0002011c08b16390066280852b19fe331c66f4007819a00643f580c9000e012402582230422009c01480251682008c5a283dd168e11ac5a1835b089a1e1a013c0190fd6032410880070092012c11180190052008c01383e307c2304c22c8c14804f00a460883e918321134235878706b6305a011c023004e00a42d384690b4611c424f83730fa21e1c16f8c1306be303a066c0190fd603240038049004a008c014804b0446084455c8ac707c60fa456584691599032600387270033001c10b851d036a15cc11380c91a4e1c3400386d918f61b0c33d86150d0a1b5c024804b043e140c01280230032009c1098e351d3e0c0c25b81cf0396033c38e816118e62b1459d82dd1d0603341f640c9844e0b3c18582b10191033e0138029019d0c2e10b851d036a15cc185820f1b4e140c01180290da21b3433d85d90a7e15541d0843b06e50c2e10b86dd1b4e0c1e18586cc859f15cc10b8503059e0c1c69986e2860f001c36c82cf842e140c28e8007059e18d438a4303800e009c014853d16d212dc067871c859f089c0da8573042e140c28e80270052112c1078d270e5e16fc75f86c30ede19ec28a8c590939089e2b98217044e0c0c36f8211059d0c0e10b8227041e07240da85030a3a008c01482cf1abe3a7c11a8ce10d860e842c1875906f63bea167c1b5042e140c28e80230052339436884e10cf610ec77c853e844f085c28e80070e221b642b98589046906d61138307036a08cc40b827f0ae6085c28e8d5906ae1b7a0dac31308860c1c18983030aea085c28180270b7a13843ac82cf0369) (ReplayFast.packedGroup 6 0xdf415d80cd0d8d023e34d8a23141604fc4f94085807e001416c812f010a0a34069808f03f21382042c69b1bc2138201fc003000a249453e4003800608644c9803e80970aec5128a0d027e27d201fc03f000608640598e5101fe058c241809b026211e4682804b033602ec4688db70566034c1a5837b010a115c1f880b701021b6448481a7147102de0028033153e0f7454e408182e600140108080809700fc0b18003043204c423c809b0166392c13280b703f2099404d80ff000a05cc01086dd0a720d842f189150be20f74516804b136502de07f8173000a00846f980bf033e100c1f881ed0101000e0b1803f0b52042c127813108f21a6c00181c11a8202dc18284e0816f15742b4827d1b96138202ac1750dad000e085824f01ae02dc34d805f1a0a398413f800102e6001401082d90aba120c2428489090e16b4159817501f2224c723804f033a14e42ce8227040e179c1f881ef0cbe115c02a800306fa0ed423f8361117503e60ba84f90ad20abc02f827f1b6e09bc07c8539040f121412681730906089c2c382e717ee36741004163825a00fa07fc0ff02c628b201fc03f026e1164099c37115610246019802d1395020612c8227145900fe01f82191196392c2ae8557038602040cd8133012105ce0028315062e2a9a048c4f109f2081c04841338336001416c84f709d6203427884f90ad20abc6f089288103001416c84f709d6203448a8219077a15a424180810266328407282b2826713c427c85691bca0ae415e4081800a0b6427b84eb101a00841588db702e6378403c88d104ca0eb44e1801109c2039c1f88259145a05044e7403f807e04dc00282d909ee13ac406855d09e213e424284890aae070c0408e4702660ae66f0820882672624048c2b90dbd020600282d909ee13ac406828d056613e42b482af1bc209c4270403f800a0b642d48d2308b204cc37181bb007e02045218091051a0e3a040c55d0ac600e4182808107010ef673a8e66807f001401f8e5907791b8e099800505b2348c242848901361b8c7238a4f0123024424284891c8e1b940188e75044e0fc471986468dcb25640024227800a00842f182590be22a9c509822713651b8e099800505b213e42b48483051a393c2d682b3055e09c432346df800a2a1c1f189dc837f06fc12b426584ca1b6236eca2f142a04fc4fe40ff820203fc51046d992122942363ca430a721b1a36bca2d01ea27aa363c05f000a0b64691802116922aaa29cc031005e27b2247cdf709c10dc600283e313cd09960d381a11469098e2998264830f13ac27b800505b20dc42418a2113d6123c0c38263143903c60788a2101e627aa078c0f101fa27c21acc1db0b1a0d64236430d861a0c5c54e430f863a0c6c187417782ee057207bc52b03ed03be07b80ee886f00144f283e3155d070e75781c30d0103be077843701ea2caa264c539076d12062408a64835f06bc60e81a117f906be0d281af17f1120626384c887670ecc240404f80a2013a2c5ccfb18ca371a092c58b02490b8e2be84cb05c519be1e5866e8d83100441e420d841a215235bc2211ac21b42353c683112a072442946718a6219c234bc5871c75083e04e8b4883d3141c10781c903d1055e23e81568d27161c474467f820e384233ac1791bfd19ce2978a6486c71b3c366836304ed19b618e8b4883ff0f1c0ff466581b20fe20ffc57b03fd198e04b8b488cb3163c11686ae83c3078460045838b062f4a323c647142d10de07b80ef16710e3e62a821d056636dc6a0432b871e10da02ac05900aa0caa0e1c1c30b5d189e313887483c31dec5f881e1159d0ca61948d6286570cac74a464d962e2ed40a28b888c8b16543224647827e27fa2c1c6470b062d8a323c13f1711109e2138c3081531644054406380ca018c34146458afe388211dc23b04f5137e26f8b94892f08c41468da10b2a125a31fc143164118d625b8e348c5f140c28e86348c47144431a42998d9a18dc2ec82988c37165413d4495867219bc24a4361800a0d841ac89b08c1f2e5c3118bc28633001418c830d15490b0653382c114e917ae01b80350831101601a803b07310b2e36586c50d9a35520abc5b30b0a351c66f406185021012001ca43000a00845088a9b149626c451f897700c20b2c0ab80028b3b2474519426384c6234a139c2730d39133e5f18b9702862c9a250c3471e01116e22d8b0516d605145d0445b88b62bdc0a18b5c88b7050409f8ae88833044422d84a0862716742f542178a3a0c4a0dec56b042d05be282841881ef03dc2674099837a05ba02ec09900b9075e2dc81d68c131ae425c89268bff17fc6298ad706b6311a300ccbf198e0a7a232c487090a13dc27886c6886330e42188c0c830f11940c345ff8bfe2b4c1ac8ad48bff0d7c1b08c448bd72f945e6853917b911962f584648bfb084410988048bf7384c29f45f98a02141c14a45ef87d216322f6c50319920b522f5c35f06b22afa169c2d307b1138e19f8ea48703155c2b48567070113864ca8910875b0eb4271446d88da17ac0a084e08bd72be409f8aea8bbf2c345d4814516e9080e1018c748b8737dc09b458d960616340a0813f15cd126e24d85c3028204fc57145c395fe05145b2446d96da2c1c0a28ba283b7170c23681db16111326264805a86eb3aec2e3412f8b8e04bc1ba45c789d6)) (q (ReplayFast.packedGroup 6 0x3ac2f5847508de102462588910f420f641f080df07e62b843a98aa3021a035a08ec03b006e3a9a011c035089200dc01184750831008e01d80351122003c023847918960f741f0802315c20ba417281210a2a0472100c03500760e640058009001a003c3cf879904ca1e443ca803500760e64100878f0b0e15cc28e82350dd108062248035006e080466184750f02110c2674265806a00ec1cc879f006e1d2c753878e84b3164428b4257851a186a125c03b006a00dc22d42498a52188a0dcc5150959061e2d38db081c736c466e81b90402038c1dd8186819301fc064420d841a225a123c4b7040502de2bf8391016d090e2958cca81931ac4064851f066a0e8c1c341f98a5201fc0fc402182f2008211ec587117106b60d681b10a7908b62cb86b8844f2e1409f8bd0844731dc0d4c51d03523342075c0eb15dd086631f8b90840f008c57083e31895080e20b86ac83cb14446af8ebd03c9080601b8b5283f30e1c32b877e835305bc0d440b18426210410981f9037a080441680b1102218e441d8c7d107233ac3668223107d02c610981f9037a02c4070883b040218e441640b18426080441681f9037a1b9c40d80b1045a1b342c9820310760f3c08b87f88407046c1e4863c8403084c1088803107e18c44088e030d76318c6db80b083f3084c04f845d107d07b624686ae8383124c0af8da08353147428381cd07d6084c34c825b058614fc16381a9063a03f402e41bd927224ec0d3c937034e06ee2a18216834f24dc28e8503040104be2c485b10aea08a4140861f0b7e170426884d30b921b3c31286af07b6091a076c08308f1031607680c5025d068e2cc81b28337357c1098ce8830b1b3c34741758a1e14244a141739ac60ffa097c1f91c66327a012c3d303220092047c2b10605020e224844d011e020c4c3893f1316116423581750da21b3c0c2819b02e6261c0ba86d50c961b4433d85051b6e226c09786b1042a255c25b8187130612e44be857d06d6022a0cdc98b127e05cc477898b1b3222fc76a8860830b262c4c3851d12d206140b985950cf6261c2828db711361ac410a8957096e066c4c1852f1ac221820cdc587048625f42be808b04fe1ad44304185931625a42c383c70c522d54477863b1b820f3445f8d9912460aec1168a8917121abc0cf83e516a105d628e8cdf19960884675898312d223bc0c3895682e7248c0b788608107023c224844d08760004041893d0a1e10842b986bb18c633cc67585bd12ce25544c08db1096e13143e3897a8107000421d808282c71b342ec8128811f113421d8001011e05cc0ba8184811f000422c844d0876058c1e4819b129214740478db70b9e223c36886cd042232b466d842507de08745e6419b8002058c34485dd0da61a3c6d3819b1b6e19f4451419b8cfa065a0b1c001089a10ec0ba808f087636dc0b141878a5e356c7188301109a0f4c1a3417382e60f240998365125904ce0998688830b0f241b2874d121505d619b86c482e70d9c486416381062234295868682671774369867c811f04cc4a48d99011d04ce6b385890e9a065a047c3c90a3a1d3446b808f115904c6200851b0d8104be44d8211130d04b61c584188007000c33f410d80061912085c0031c85040e0018e7c81ff000c25740f980060922078c00307a1033e00180ce81c3000c07040e9800620c2072c0030ced034e00182de819b000c1fe40c18006092a036c00300d902fe00180c08177000c27e40b7800615b2059ccdf12bd02c641e82211035026e25b827f0d59024628e8523132d023e2c4822906c63252042c4df0bbd020e28e8d57025102061b686b880e710646e5831280df0c9c689405f99d6337c665894e80970c74264403f86561af2012c4050941001607980048043157c0de40118882330465f8543066e15346628422800f163c039400583461592001c0050006119c5404005800a11d400140058006048c001812b086e00840024003800600fc0408007000a0b6423484710b8e04e40dd856904ae04340088b4d0275001e24284870006105c35f85a70632020423885ab00be04b401281bb0096117c232806f06c2001c1828a43033e03c44808187004a020c1018a0c800f13dc27c800680df00145178aa914e615e44da8a1501fa0d6c02e400780de001c270405f8096000c02f847106e9017e040800308e216ac0258417083a117c2328137037615a40728b4d043a0acc0088db701d2017a041c00505b2348c02e89b68103000c22f8a31000616ac22f82c080bf123c09b404b88d2000a01fc5ab00050096048830503d900861ee83e913c5000e001800505b2157427b856709f215a42758489090e02040428219047a118c235832f008a01440dc8a81025a0de41e1802101a617d400b837b004a061415e84071bca040c0254021847a06e40ce80ff000a008424284870d36017c04185391d0e00fc726866b156102160408003021611ac042813b049e154406b869b0022023c0e083bb1a0e1382047c00308c611ac04080850276093c34d85a91cc2001416c84830c8e16b2042c00308c602040968a808103000c231813280ab02c403c403f861a0012001c03f0432000c4c988c0807f000c01f8e61010a13e42b4848509120ab409d85a908b2023c1468e4703f20154521855d0ace1214243805f081614e40408e4d0612) (q (ReplayFast.packedGroup 6 0x18c10d85ed1c6a079418e81ab06ae33840cd84c301fa1904319828a8437021c132824103e715142a180630426141c28e85b30b92180436886d50c2a19ec341864b1dd2096c14e806506aa0b0c163809d035607ca031c2130a0e14742d9821b05f608842c482850da21b3c71d86150cf618a42a28549003e3ba414e826b013a103c0318205840a382a132c2650ade085a132c5070a3a0b3413f82db04ca0b6216dc51d040615cc31a42d9810e084c283851d116e1e8c3d28e030aea0a2414386c30bda38d467086150f861882166c57306ad0b062f184e903c5021e0e481cd0a0e147404381d1124e15cc67085611c6a1ae42a08186810f072410985070a3a0ac4160889f10f21c6c38f819b0bda38d41ab8ce1029e054404342c18426147416085c90d9a1b542ec864b058636dc05c82811baa230a160c5891b6e061a15cc47d0a460fb2081c8ed0b2a040a156c58700150aae0a8814f036a2d22154c16118e61acc0f1416782ce078a040c08103a101b62dd82a9057e08e415684ef09ea13ec036839c85530aac31384f509f60e7213ec57b1a910026004824284eb337c675898101c6255212ac59b01d1071632480ec837f0c6c756410f8b2212ca02bc4c700ae014c2988671021e0bf40c88016830f23d447c80b991ee140c05c88eb0022234c12a88db07721d2c6b388e30b0a114c6c588f2817321dc77988db11c60a542b985291101016622980e319ba0c040c383a90732102432780ec8047016402881c5004602e40df40d585260354181426d88a239020b9c17305d902ce13686d119be02cc4b8426d8d0a1a34254898f0caa251a10cc33101d502ce69a80b2818b06e4062411797b2045c187821884d3239c71f42658ae61a5a106c5b70cb107562c481d4814717f4106404b8146012a08bc311022d05d6281817484c70f241b140f18b4603c212cc2a9047e31ba09dc137049e04ea125c6690829021e0d8862080d301a4043421f89d218aa0c4c4b7031108066758ca9070907ce07e82da83cf0cec19e85d283af114c0c38e3083a30744441888b19d61b342ec88890ae6357c40041d183a20af44438801043a084c60641d188a2222c44282cb111106e6118857f033e040c13a8c9e836b340c2c0807f074e07442f281f2834f053c68b82c883070ac4014416d8b0e176a088c51d02210596266816d1bf5057e134869c82af14242b88ec8823b15d42878e3a81c70c04229818701c6102208bc31b063e312207fc10901fd02de22c846b08de11a4076406b817e01aa003c007016d03b600380ec8107001c041410f800e120201fc007007d03ae003853681af001c1dd40b9800e02e205ec007022d0266003818280e3001c1e04067800e0b8202dc00703ad011e0038164808b001c1df4043800e0ec2020c007073500ee00383968073001c1c64037800e0e0a01ac007021d00ae00383728053001c1b74017800e005a011c00700b5003e1268e3a801714742fd4007800e118c01a803700161062006c055026d002e23b800680130d1436840078046035c0008cdf0d9a119c22f845900160024006800f000e1fbc01587950e8e1eec22780290f5100ae22886cb0f75001e66f86d10cf6001c015825d0e0900ae01c87c10a46161401583690f1500ae25c87d50afa12dc25181eb19be1b4430a803b001e00d402381b90a2a3a440af802b0f32321427187050a5a01c439484b103cd00ae25c87d5096e0f2400780470afa06e474882d919be1b3466d802b0016003419c8ca5085201043d786ad0c1a026409c4041897612f466f86cf0cce1b4434686570a46161417c81250a4a0fe41c4826d059a104c1ef80bd00ce178c0ab81590ba900e6228844f0f321ebc014c2f90495001e2818cdf0d9a1764368867b0d1a148c003853d04ba00a471c86eb089e0472014c6e9041600ec01c803504c612c2003ccdf0d9a176470185850086010401d8035008a011c25b84b9000e03ac22881b5005207d40d38d670f69069e2bf8035007606d4020800f006e0114023849905ca089427182bf09620e4a014c00d008a1cdc2be8eea800f337c36685d9000e00a42278503023b15cc12a8d5f0dd903ae6ea86e8805337543754007897212dc66f86cd0bb2380c368865705f200a407581f519be1b44346852505f21b342ec86cf0ae6001c6af86e081d7003402287370e6615f428a8eea81af035c01180eb023a1e4c3f1845108a61ee43a587a6823b00ec01c82590b2212d4259852f096e1e5c3cc871904e637ba075c03b00721e7c3f3852f1b09035e01180eb0fce1f8c3ed85030a52035a075c02308be03aa088c5cb0d3a0972075c03b007209642c884b50966146425b84c50b5200040758111023a1c94389821b0db5047667586d10cf637bc3ae87cd0b1215c411a86fc82231fbc3ea87630e5214042c482110c0103ae01d8039006e09ec2b58231047233ac20686d10d9a19ec31b85d901d61de439486a50e8903ae07587a90ee2087c39f40eb9bde380c38740d78ae609543dc844f0f4e161c11a86f48047008c0888201007600dc06b8ea7007600d43d98c83034e113421f889081af008c100803b006a00dc07580d700010446100803b006a00dc3fd80eb023a1ebc06bc339007600d401b8d3507961b3466d84290222051423a8b1e8047080401180350076010c005800f006e) (ReplayFast.packedGroup 6 0x4641388290ae6004440f882b0b0e0a6a008c82900223bcc21f8820802320a44158827004a01c440e83b910360204779801110410206040882b104e135440f4071810220a44158827114a34d44108ef3103d0096413802500e1020636685d9012d0096414882b104e140c040881f1de620842a3881d004a20942c280970d76318c65f4097905204a441340819052209c0b1882b09aa209a012c1d719ba0c04229802480e31ffc04b8819105220ac04088211de6207c2c385cd0d9a17647018071101d025e414850303a620aa040c8290a421a1c415405f808a3bcc2dc805f0b3e03fc23a85ab0102160c15e82bb010f063c11d408188ea11242dc807101e2170c20c405f808a005400984491de602040438155087a028421a84330c9a13ec279856b00be0afc052809702b902960a981791cfe062c0c884e701d6118425b84cb10e202cc0ba85731c760a6c294895c80bf3bcc0228449002a02040438155002610f4326843509f613cc219856b0abe0294199814d0b6636dc02f8179031a064c13780eb049a139c26584b710e202cc0ba85731c7616fc2a585870d4e1b0a02fc27b015209fc12682c50c86318c02f40a585760af40c7827b04120a3c11240a1808a004c043843d02aa3bcc00a8081089201c421a864d09f613cc15d82bd0c2e063c04bceb10411021e7798045002a020422480ed025a10d2040c0e7020a0712031c271020e0392019cc7f0b9900be019802f07f100a60148294806310b405e4027878e15dc10640058052018c04b802900c6009c0408004804f14742e485db0da200c430a80af004d02062c380290b2a020404389530a5e35840504097816e020400c81eb0fc2257c4a380270836105c117814d1d85009e04082130a0e14742e486010b161ad436884c1097e03f430a867b03d2083c14e4005800a00a400c851d004e23f476a8527118a0ac435c4027810214742c88097004e14bc6b086d1192a1a4c65f4027810211ec10985070a3a16cc46f8ed50442162429382fb11661b4436786010bb6244c13080d30c2a0f140f68026812f084c283809711be3b542c482fb1166180413f857f048d018e014847b042614742d980630141025e66e81891b61021e04080e30149018e0e48615081e07a202cc1a70bad001601480810032141c28e808700c600140fe869d18c6186464a85cd0d2223f446f858702f23374474400580520204043806303de006410985070742001430085890b0e23f446f805911d100160148081010e018c0f780b7043a0724109851d0b66130425f80b9057e302c2e786d1195a111c348872b0cba0d4c04b8c63075e197c31681ef043a084c30886431da602bc5a4814f05922f1c080800504b211d45be40b9805202044898609119e164429786b6810f07bc10e821303350206283808104e607f2040c5b301420724656850d06fe1caa031c06303de165410e80290426147448985bb0472029404089530b0e17243688615010e3b4c2d5841d116606e413d40a5882e021c050c6d10cf9021e30a867b1da6097408988b280c707bc05b821d005200641098063082e115422980e3130604cc58780a5128d018e0f7821d0052006410985070a3a020403184b7053e184c30086a10a86161c33081c11171018e0d18062810305e465085db1b422f9c11e40638d72106c2dd85c90da2185476988c50afe125c0fa8109020500a62838087010205bc03180a1124e02e40e480b701e6097434584b712b604744c7839f066e00a44be411d8ce636c40bc816d12dd03ce0438063010205bc050892701720724283851d0b661a7c34e8c63197e152c01d8695066e25f2050c06304be02040dd82130a0e147408e85c91c761b4436686d503e6185433d85d90c96072c14e812905860b1c1af81ad01fa0a2c10f81e280c7020410985070a3a061c76a82210b121b4436786cd0c02185433d86290bb20a7418e83ab01e615840318129003e0bec2a481cb06be0a14141826b05810206040818702be01d628382130b12180428e82210da219ec14e831d0daa192c36786290c2a3b542b08063003e0bec1638549039e072c1428283014209ac2f185f10c0e01d40b3415f810203ce0c382210d9a18dc3db8ed5124e36644614081810e084c283851d0102044407980b91c6a150c30040f38426141c040815f053d02060438213096e02040f7821d01e6066e14b8f0881e712dc04081c90b2a097c04382130a0e14740cd87cf0fa6249c01d897d0402173c4ad86d10da61b5465686570cf6180c32586910e560a740bc81a5012e0c7423f81b305562d2432d898f059203cc1cf8181028e04540f3419b83923b140f982168103021c1098081043a227c05b862f03a2300c01d843f1131020604382a706da066c05c8dd50d76318c28e80810b0a17220cdc51d0c4607342e58df50fa6263c66f86110d3a088a05cc927054e227a043c19b0172021c0c38ed51185021e12f819b0356227c0cd80b911861f4c3e780870426141c28e820112b621dc4be85cf05ce3b0c3688289050e054465686570cf6097414e831d05560ae431041ab817236dc15940b9835602e411086d50c961b3431b86d10cf618540cd82b10fa606a449341ab846215fc0cd80870a3a1f4c15889270c72172c6fa897d0c221a7412a81a9092225ba0cdc0870426141c28e82650482)))) (q (q (ReplayFast.packedGroup 6 0xb400784170056261c2da822910f636ec0bc80d905ae0f140cc857b1322360c24e8996809300b401e892d001e105c6e288c703b2003c6db82af11fe08fc6e882811a8a308201ec99d005618e44c3402d933a00ac4c388a31b4e1b3431b8063133a228c6d386cd19b61b44656852b001e105c05b802b130e1a244a4887304021b244b0807b08a60cfc1dc822f113a0ddc0aa812700d900ae779800f933a015c43b898700ae25cc2c3802b11fe0164024800f05de017c0bc85cd007a19ba007c05912e6015c01588ff005a1b3466d8e3f066e00f40bc800f00bd00f6272897300b218740338bf700a900b66df8972801f016c4b983cb0b0e0fd41fc80db01ba036402c861d00ae0df401588ff0fd21fb44a483b9009e00f432d800f005a35bc71f402d8fd21fb427281e702f6056445182a10059003e18d8587001e378c03a82690c0a137469c404f80ae2f041ca846708d901264c3805900b625cc1e5805706fa161c3f487ed132e024466f84db0da21b34369868d19b6180c71f804f066e25241dc804907ea129c25581a5063e01d45de8c6707ba2eda03ac00f1bc60522024c98700b225cc4cb8cdf0d9a336c71f8337067a0c2c30e858700ce228c02485db10e5019e01588ff1b6e018e496813510e501264b982f119be1b4c30187e9114605fc0c0804918c201f40a881488093015c4a483b912e6013c1be802b0fd21fb40a58049001e08745d6405980b625cc1e580570b0e00ac47f87e90fda046c08c8115125a36dc451887317ee14ac2e685db0da21b540bc8cad0c961b240a2807d07f233d4177831100be265c0bf82f70302174c02c405f8a5e3aca02dc9730b0e199c36785cc80af258401588ff12e6015c02f88a300b605e40ca8323132d016e02b892d0a5225cc2c385c90d9a016c4b985290b0e17243668cdb00ae24b436786670c6e017c451806300ce1c244c385b9005623fc035c2310b2a043414683c50cca09ea033c02b11fe25cc272844b118e08c41e383f901b2095a031c02b11fe25cc17782f917be265a02fc92d0a5225cc2c385c90d9a18dc01588ff03de1a9403f82bd118e19d435540578a5225cc2c385c90da232b401588ff1b6e015c451405b83fe231a015c02b1339015e1c288728057097c02b892d0056061202bc05704be366202bc973118e370431481848057065c4b9802b00ae2582015c197052e25cc06f899d02e2261c228802b05762e2202bc629196605e433380df0b1e0f1c239802707f2265c4c882ef10fd015645185d112e501260d0809503e234fa016cdb7125900ae19084388043000402b84210ae60b5441e805700aa15cc77982d510aa015402b8da3036e15cc2df84d11de631e436786670da21a3465684ff09b20b5402a8d750abe15641368343087615cc2dc82e31092344c01080bb005601244368e39005a0492015c849101214d403f81fb098a05e4087402180aa13d4015805b1066202415e832d00fe07ec010801080af000435d8c6319e633ac02a8ef310ee210a02ac057000215cc02a86bb18c633ac66f8cf3108a217442780e30022158442f405580ae15cc02a40578596000202ac2d510bd008e011853a80a70694007404f829e036c0a3404d81ae164c20b845301da352c075404b9902369a020c3c70b0e09f2013c47b004d00fe33d86150426139426e8339067a3ba414e80cb19a100c6485890d0ae6243c01f81bd0b0e1474018402d882212dc016403f921e243401f88cd008210fc48280e111560c1c33e4041921a15cc48782eb0aa900fe487890d007e055c483403f921a20b4245890f00ea242a018c235105900b600185ae803b13340b48dfa802f0d04033400f805a198a003c2271765000e00e85ab0b4a16840078017051a020c14882930b52000c23180430062020c2318ed70b7201040c180130576001c1948080806316e412780bf04a2030419480410306127c00982bb00aa0782001c00f051a16ac00b80ed08a2168477980830b4a04ec6fb8183057616e4001804c803b16ac007801701060a44340813a802f16840078017017a0d0c04c82d1085e0f5c1e7834f069200c42dc8293051a1694072801d1a26315c02b8183056e025a00ec477052216ac2d48218802f11bc2338434801f017c2d285b9009e033c05080790b4216ac2d4803f05460a9408583d707aa10ac035846708c603bc0078053026e070c6fb81db094a01dc00b80630bde007423683ad093616e4066811701f63a440ad83e1035e179c32f804b0109018e4c282e304de05da029c00f009e017c2d285a1014201e401f82a308ce16e4035810b0856170c2dc806b0856033c0ed84a507d216340b98053130a36dc70681310935003e027805f0b4a16840508079007e0a8c074846308ce16e4035810b0856033c2d585a906a204dc0e18df703b6126c236835906ba03340b989851b6e09bc08780a307663bb45fb85870aea003a01fc0a1016e00fa02fc451009f02842dc85a5014a018c02f84190892013a02fce4100f204ac0e3805f0001013e21a81c7069e02340448db7009d029667780a1856601e204bc1c7011a1932040c081012e30cc1f08b4a812f0f8c1ee8b4e8103109c61d403f8056077401f82af069a0d3c11f801680f316942d085b900d602dc09e8139015a119c21a88dd069e01e2038c239056a09e2012c3c51b29) (q (ReplayFast.packedGroup 6 0x15c09b80690b89008600a8001016e00847798417042614742e7804f05ce1b4436686d5096e09fc34286150cae19ec66d864b04060a74163857d07420534014800501da114c01588bf1166009c02a887d026600fc0a08d810b2d00ae1d082a902c2142c0094027917e1aa44594021882e084c28e857f009e026c173401b8d16004a004c0010a3a0024024800100363bcc0048877004e215c010851d0b9e1b5432586cd0c6e1b3c33386d1195a0914289880b0056010440a402b909616e4015886f17be0db4037822a8057161c19182f902f201aa013c51d0b9e1b5432586cd0c6e1b3c33386d10cf6185470e81a90aa6153c01787ac8043000428e801b10ee3bcc2e786d50c961b3431b86d10cf632b430a86cf0012144c01085270ec206a2010c6670c52004442b884b101632cc0bc802708e600a424e886e801300543b987770056141c109801b0b72107c000851d1de621dc00684491236244c02782e70b0e002415683a5074e12dc13f81b1006607441d1814f002617a433c844508be156c27380210b2a0db41ff86088043246c15d88cf023e33f200ac0150001006e000801b006204cc0104031802a248a010c0010596000400d802102a2053c28e802b009e173c368867b053a0c7436a864b0d9a336c32b8cad0c2a12dc28382130eee1dcc1e482c3007e06b42148b490bc6046408a814100ba0e141c48ee903a20bbc0e585d505e60bd4116891a80430004015851d0d45006e00d80210c72218200dc51d0426141c31181110b960fac0b781cd0c861a7400d86391c460b1c161829d0f7e01940a78151040900ae0108834804722cc46f8ed5109500760498ea6802f113401582b10b76031424b8043002d004e000800f002600562b9821680271e2400a81bd0b0e004c018800f0a3a172436886cd0daa185433d86370c9606a441f4013801e004c46b8015037a161c3c2851d0cfa1b4436786d5195a19ec333864b016200744568237078e223c0d3883f009e080414e86910d920c74029401d8026235c00e8db7111d007600a81bd0cfa1b5432582c702a214741738289050e1b4465687890f0a07bc01a8019127e21dc4998201107d006633e86cd19b61b4433d8587079638fc24a84d7042a19b40fe40158046003c00e88ad1de624fc00a801311ae173c36886cd195a19ec66d863703be00c401a82390b76006201ac88f107e012c0a086c880333bcc49f83c9111e08442cd86a9085224cc27284d701c6114c0fb821503fa006403d84b707420bfc44e81730959008e00e88ad1de624fc00a801311ae173c366863703be36dc018401d8026235c00e80311de618e449f401d846215fc2cd82b1006e36ca009c013002b14740074013803a06f4779893f0b1232543678013002a34f40184015803a06f43148ef3127e162400a88ad0452099c0bc8cdd128e11f413b4015803a06f412f82b1046600ac2c9841700460132009c25f192a1b3449980131b3222b400a800e802718dc00e81bd1de624fc12f803103be004c456401d84be00d464a86cf0c52370400e88ac806b14a44998877127e05c4018868f04be1b3c3148dc11b3222b200ec6cd0c6e235c41f87b71b3200c200aced5107d004e1e4841f11ae162424a804701a100360068045002a112400980c30209004e009803b008a30a415d82bd0b2a000c0434013801a21dc0228013087a00542248ed7024e048c7208ef3086610d408284ed001e11dc001801d00a239ec03784e6803b055400e80eb006a132c27340518c1e194c53585ff037a11d40008059040e14742c383e71c7624ca006cef3008a004c224800d10ee016c0448051015611e400785a700e6160a02dc419001b067c2248045002a3bdc23c804500261124720800c80b3016402d83e1171a2eec0a28b1a80b72e2c58c81451771016656f8b2d028a2cd202bc58308ea01642c1864d014e11d461e8b89187e11dc61c805b07e630d418d8bb502a6006c04e835f1d0217cc2fb81bf0ca206741db832500ad016e2c18475187a0c6c5c480f5176a0f845a8812115a202741af8e81049617ca02bcc3f187a10c45c48c39176a310405a80f506362fec02b805995a204843054057803602741af8e810be228da00cc945129a251c00c888e80ab231425c88c2809f1e742e740438a2a05940214017851a0ac404783fb05ba067c00b8496807b22fc14088ee805b003c5fb8213004100ae15880d4802f14540b58016801f00ac0168001001e15cc3a5800f19e61b342ec8d5f10bd00ae015802d0002003c1658966805b00ac027803d0002003c2b9802d0a223b246ea81970d7636dc6318dc8809f0004015804f1232161c00785730b9a1b342ec8db4809f00040278587001e00b414c85cc809f003c2248021000200ac00782490bc22542024c623004100f6000802b001e15cc01e8da70d9a17646af8854807b000412186cd0bb2003c6ea802d8042003a015c001001e0b2c015803d0d9a1764016403d9de609d2016cdd5004100ae00782cb1de615cc0cb832d025e248445e82b10466164c20b80d5004601344aa81d50041003e4ce800f0056261c024845312c233ac3668cdb0d52003c01e892d0092114c4b0899d19d6011c46386cf0c5200b46db88ff0b1236ec09f8060809300f4496802d001e012415a88ff009e011c463404f933a1a3c36786290b12) (ReplayFast.packedGroup 4 0x161c28e85cf0d9e199c67a80d90b2a00242d580708033002400c8db700590066000851d002a00142e786d50c96205400482e7058e0a1c1448db7029a020c000851d002a001443085cf0da219ec32b8cad0b2a002411c825f0dfe16ec10e880b0036212c00c80ed07420ee404f853e8033114c00c401b8672340c0fc84d9036a0a7a00cc51d10c2173c3668cdb0da2195c65686ff0e06215c003845706fa002e09983cb02a214742e786cf0cce2d2400c831b059d001e42b858710c2002c47d84d909fe135c2fc809f109603dc67c8e3f07fe0ee41698145018e2dea002c001002a001c00d80b70012147402784b703ea173c368867b053a1854342821305ce09fc045857d005200146db802b10f9006e000851d004200542e786d10cf60a741d086d50c96185402784b7000e084c004802705620b9c00f82c704fe053427380ed005e21dc6ba801b004500be000802f02a2053c28e804f0362173c368867b053a0c7401e845706fa04cc5a4402f8ec23b543a140278002084c28e802704fe0b9a013c0010012001c28e804f096e156c6904007800e1654000851d0042173c36a864b042600242dd82c708be16ac07f8071043a1712003c0010a3a00842e786d50c96084c00485bb11da0b1c05b85a308be167c23a8007004e0ac407c40278832))) (q (ReplayFast.packedGroup 3 0x39e2005c339092a00941c4400780020014001801104421b3c31480150dfe1c0c016821d10160afc606846708be118c5e38c09180e053c0a8831b000e205443d8dc102fa19aa003c0031b320022001c005002a00240008239000615fc158803b0b2a218409980130072005a001c005002a0024000851d000e36dc43b800d000600b4405884b08be173c06486d1002632b433d8d751a06139c26c8252800f16540028015102a002411c825f0dfe1c0c2dd80010a3a21842e786d10d9e1b3436a8cad0cae19ec3338cdb0c96006420b88570b0e0f2c1fb801f005a087440580b705ce0b1c00d8007050e002a00fc4110002) (q (ReplayFast.packedGroup 2 0x18a400a8009102a370442b800d082e002a006c005002a000c0088001044200342248860801b10ec114858904c5002e00882210d9e18a440a8dc110ae16246dd887b02f20a040ec86d50c961b4432b800d04160b142c980d90a3a053409f81431de62184005884b0a6608bc2298209003a03b2006c0110a3a) (ReplayFast.packedGroup 0 0x78003001236640038001000a000c00882210d9e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20322 : (runProg 6 (evenMask 217) (s20322,get4 s20322 0) p20322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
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
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h15 h30 h31 h32 h42 h47 h64 h77 h78 h86 h96 h106 h112 h120 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have good : Claims4 f s20322 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5059 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1161,Z6226,Z1161,Z1161⟩,⟨Z2232,(R (R Z7643 u30 30) u31 31),Z2232,Z2232⟩,Z3422⟩,⟨⟨Z304,(R Z5221 u127 127),Z304,Z304⟩,⟨(R u32 Z1395 32),(R (R Z6558 u30 30) u47 47),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u57 (R u53 Z2525 53) 57),Z3776⟩,⟨⟨(R u4 Z566 4),(R (R Z5505 u120 120) u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1808,(R Z6937 u31 31),Z1808,Z1808⟩,(R u53 Z2754 53),(R (R Z4182 u86 86) u126 126)⟩,⟨⟨Z930,(R Z5828 u120 120),Z930,Z930⟩,⟨Z1984,(R Z7235 u47 47),Z1984,Z1984⟩,(R u121 Z2981 121),Z4472⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5094 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z6306,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2304,(R (R Z7702 u31 31) u47 47),Z2304,Z2304⟩,Z3550⟩,⟨⟨(R u4 Z352 4),(R Z5303 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1473 u31 31),(R Z6642 u47 47),(R Z1473 u31 31),(R Z1473 u31 31)⟩,Z2611,Z3828⟩,⟨⟨(R u78 Z689 78),(R Z5562 u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u68 Z1848 68),Z7022,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2810 53),Z4233⟩,⟨⟨(R u4 Z976 4),Z5958,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2030,(R Z7300 u77 77),Z2030,Z2030⟩,(R u128 (R u124 Z3085 124) 128),Z4592⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5137 u86 86) u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1288,Z6386,Z1288,Z1288⟩,⟨Z2356,(R (R Z7794 u31 31) u47 47),Z2356,Z2356⟩,Z3613⟩,⟨⟨(R u65 Z421 65),(R Z5396 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1623 32),Z6787,(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2679,Z3876⟩,⟨⟨(R u15 Z707 15),(R Z5686 u127 127),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u117 Z1903 117),Z7110,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R Z2885 u64 64),(R Z4306 u126 126)⟩,⟨⟨(R u68 Z1013 68),Z6046,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u112 Z2071 112),(R (R Z7385 u47 47) u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R Z3181 u30 30) u64 64),(R Z4644 u126 126)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5170 u86 86) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1343,Z6477,Z1343,Z1343⟩,(R u112 Z2487 112),Z3696⟩,⟨⟨Z517,(R Z5463 u127 127),Z517,Z517⟩,⟨Z1744,(R Z6898 u47 47),Z1744,Z1744⟩,(R u53 Z2731 53),(R Z4132 u86 86)⟩,⟨⟨Z882,(R (R Z5748 u120 120) u126 126),Z882,Z882⟩,⟨Z1942,(R Z7184 u77 77),Z1942,Z1942⟩,(R u121 Z2938 121),(R Z4363 u126 126)⟩,⟨⟨Z1088,Z6146,Z1088,Z1088⟩,⟨(R u42 Z2149 42),Z7481,(R u42 Z2149 42),(R u42 Z2149 42)⟩,Z3341,(R Z4703 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5069 u86 86) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1178,(R Z6250 u77 77),Z1178,Z1178⟩,⟨Z2237,(R Z7655 u31 31),Z2237,Z2237⟩,Z3491⟩,⟨⟨(R Z329 u79 79),(R Z5233 u126 126),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u32 Z1406 32),(R (R Z6589 u31 31) u47 47),(R u32 Z1406 32),(R u32 Z1406 32)⟩,(R u121 (R u117 Z2551 117) 121),Z3784⟩,⟨⟨(R u68 Z581 68),Z5527,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1817,Z6942,Z1817,Z1817⟩,(R u53 Z2758 53),(R (R Z4187 u86 86) u127 127)⟩,⟨⟨Z941,(R (R Z5834 u120 120) u127 127),Z941,Z941⟩,⟨(R Z2003 u47 47),(R (R Z7262 u31 31) u47 47),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u57 Z3012 57),(R Z4507 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5100 u86 86) u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u57 Z1239 57),Z6322,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2321 u47 47),(R (R (R Z7738 u30 30) u31 31) u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3575⟩,⟨⟨(R u68 Z366 68),(R Z5326 u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1496 u77 77),Z6658,(R Z1496 u77 77),(R Z1496 u77 77)⟩,Z2635,Z3832⟩,⟨⟨(R u78 Z693 78),(R Z5577 u120 120),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u68 Z1857 68),(R Z7037 u77 77),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2820 53),(R Z4248 u126 126)⟩,⟨⟨(R u4 Z984 4),Z5986,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2042,(R Z7305 u77 77),Z2042,Z2042⟩,(R u128 (R u124 Z3096 124) 128),(R Z4608 u120 120)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5144 u86 86) u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1313 u30 30),Z6422,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z7821,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3617⟩,⟨⟨(R Z436 u77 77),(R (R Z5414 u120 120) u127 127),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z6823,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,(R u124 Z2701 124),Z3880⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R (R Z5703 u120 120) u126 126),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R u117 Z1911 117),(R Z7115 u47 47),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2918 57),(R Z4310 u127 127)⟩,⟨⟨(R u53 Z1027 53),Z6070,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z7428,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R (R Z3232 u47 47) u64 64),Z4674⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5181 u86 86) u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1364 u31 31),Z6486,(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u128 (R u112 Z2492 112) 128),Z3727⟩,⟨⟨Z543,(R Z5479 u126 126),Z543,Z543⟩,⟨(R Z1762 u106 106),Z6910,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2737 117),(R Z4148 u86 86)⟩,⟨⟨Z894,(R Z5794 u126 126),Z894,Z894⟩,⟨Z1954,Z7194,Z1954,Z1954⟩,(R u121 Z2943 121),Z4374⟩,⟨⟨(R Z1100 u30 30),(R Z6170 u77 77),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u42 Z2154 42),Z7504,(R u42 Z2154 42),(R u42 Z2154 42)⟩,Z3355,(R (R Z4713 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5076 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1191 32),(R Z6270 u77 77),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2242,Z7662,Z2242,Z2242⟩,Z3527⟩,⟨⟨(R u4 Z335 4),(R Z5257 u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u124 Z1435 124),Z6606,(R u124 Z1435 124),(R u124 Z1435 124)⟩,Z2581,Z3800⟩,⟨⟨(R u68 Z592 68),Z5537,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1827 4),Z6976,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2762 53),Z4194⟩,⟨⟨Z956,(R (R Z5858 u120 120) u126 126),Z956,Z956⟩,⟨Z2012,Z7278,Z2012,Z2012⟩,(R u124 (R u121 Z3027 121) 124),Z4524⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5110 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u121 Z1265 121),(R Z6338 u47 47),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2342,(R Z7771 u31 31),Z2342,Z2342⟩,Z3586⟩,⟨⟨(R u68 Z373 68),Z5368,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u78 Z1532 78),(R Z6678 u47 47),(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2661,Z3841⟩,⟨⟨(R u78 Z697 78),(R (R Z5586 u126 126) u127 127),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1865,(R Z7053 u77 77),Z1865,Z1865⟩,(R u117 Z2845 117),Z4266⟩,⟨⟨(R u4 Z990 4),Z6006,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2053,(R (R Z7340 u47 47) u77 77),Z2053,Z2053⟩,(R u57 (R u53 Z3110 53) 57),(R Z4618 u127 127)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5159 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1328,Z6450,Z1328,Z1328⟩,⟨(R u112 Z2429 112),(R Z7834 u47 47),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3651⟩,⟨⟨(R Z461 u14 14),(R Z5430 u127 127),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u65 Z1692 65),(R (R Z6853 u31 31) u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2721 53),Z3884⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5721 u120 120),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1924,(R (R Z7142 u31 31) u47 47),Z1924,Z1924⟩,(R u57 Z2927 57),Z4322⟩,⟨⟨(R u53 Z1036 53),(R Z6090 u47 47),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u121 Z2123 121),(R (R Z7450 u30 30) u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3237 u31 31) u47 47),(R Z4686 u126 126)⟩⟩,⟨⟨⟨Z228,(R (R Z5186 u86 86) u127 127),Z228,Z228⟩,⟨Z1373,Z6514,Z1373,Z1373⟩,(R u128 (R u112 Z2497 112) 128),Z3737⟩,⟨⟨(R u4 Z551 4),(R Z5487 u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1773,(R Z6920 u77 77),Z1773,Z1773⟩,(R u117 Z2742 117),(R Z4169 u86 86)⟩,⟨⟨(R Z913 u86 86),(R Z5809 u126 126),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1971,Z7198,Z1971,Z1971⟩,(R u57 Z2951 57),(R Z4408 u120 120)⟩,⟨⟨Z1135,Z6190,Z1135,Z1135⟩,⟨Z2189,(R (R Z7522 u30 30) u31 31),Z2189,Z2189⟩,Z3373,(R (R Z4718 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5088 u86 86),Z35,Z35⟩,⟨Z1205,(R Z6286 u77 77),Z1205,Z1205⟩,⟨(R u124 Z2276 124),Z7678,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3536⟩,⟨⟨(R u4 Z345 4),Z5286,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1469 u30 30) u31 31),Z6622,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,Z2607,Z3809⟩,⟨⟨(R u15 Z614 15),(R Z5555 u120 120),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u4 Z1834 4),Z7011,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2806,Z4212⟩,⟨⟨Z966,(R (R Z5865 u120 120) u127 127),Z966,Z966⟩,⟨Z2025,(R Z7290 u47 47),Z2025,Z2025⟩,(R u121 Z3040 121),(R Z4548 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5127 u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1274 121),Z6358,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2347 u77 77),(R (R Z7784 u31 31) u47 47),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3593⟩,⟨⟨(R u1 Z389 1),(R Z5388 u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1601 u96 96) u127 127),Z6736,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2667,Z3868⟩,⟨⟨(R u78 (R Z701 u77 77) 78),(R Z5678 u126 126),(R u78 (R Z701 u77 77) 78),(R u78 (R Z701 u77 77) 78)⟩,⟨(R u53 Z1885 53),Z7077,(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2878,Z4293⟩,⟨⟨(R u68 Z1006 68),Z6022,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u112 Z2058 112),(R Z7372 u77 77),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u121 (R u117 Z3148 117) 121),Z4632⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5164 u86 86) u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1337,Z6462,Z1337,Z1337⟩,(R u128 (R u112 Z2483 112) 128),Z3686⟩,⟨⟨Z493,(R Z5453 u127 127),Z493,Z493⟩,⟨Z1712,Z6884,Z1712,Z1712⟩,(R u53 Z2725 53),(R Z4122 u86 86)⟩,⟨⟨(R u1 Z825 1),(R Z5731 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1935,(R (R Z7179 u31 31) u77 77),Z1935,Z1935⟩,(R u121 Z2933 121),Z4350⟩,⟨⟨(R u117 Z1064 117),Z6118,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2131 u106 106),Z7474,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3331,(R Z4694 u120 120)⟩⟩,⟨⟨⟨(R Z277 u86 86),Z5202,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1390,(R Z6538 u30 30),Z1390,Z1390⟩,(R u112 Z2502 112),Z3746⟩,⟨⟨(R u4 Z560 4),(R Z5498 u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1782,(R Z6926 u77 77),Z1782,Z1782⟩,(R u117 Z2748 117),(R (R Z4174 u86 86) u120 120)⟩,⟨⟨Z917,Z5823,Z917,Z917⟩,⟨Z1975,(R Z7229 u31 31),Z1975,Z1975⟩,(R u57 Z2955 57),(R Z4416 u126 126)⟩,⟨⟨(R Z1154 u31 31),Z6206,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2215 u47 47),Z7573,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3382,(R (R Z4731 u126 126) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5061 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1163,(R Z6234 u77 77),Z1163,Z1163⟩,⟨Z2233,(R Z7648 u30 30),Z2233,Z2233⟩,Z3465⟩,⟨⟨Z317,Z5224,Z317,Z317⟩,⟨(R u32 Z1399 32),(R Z6570 u31 31),(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R u121 (R u117 Z2538 117) 121),Z3778⟩,⟨⟨(R u68 Z574 68),(R (R Z5508 u126 126) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1813,Z6938,Z1813,Z1813⟩,(R u53 Z2755 53),(R (R Z4183 u86 86) u126 126)⟩,⟨⟨Z935,(R Z5830 u126 126),Z935,Z935⟩,⟨(R Z1998 u47 47),(R Z7253 u30 30),(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z2999,(R Z4498 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5096 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z6310 u30 30),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2316 u47 47),Z7728,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3564⟩,⟨⟨(R u4 Z353 4),(R (R Z5308 u120 120) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1474,(R Z6644 u47 47),Z1474,Z1474⟩,Z2613,Z3829⟩,⟨⟨(R u78 Z690 78),(R Z5564 u126 126),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u68 Z1851 68),(R Z7028 u47 47),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2817 53),(R Z4238 u120 120)⟩,⟨⟨(R u4 Z978 4),Z5970,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2033,(R Z7301 u77 77),Z2033,Z2033⟩,(R u128 (R u124 Z3090 124) 128),Z4597⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5139 u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1302,Z6394,Z1302,Z1302⟩,⟨(R u42 Z2365 42),(R Z7800 u47 47),(R u42 Z2365 42),(R u42 Z2365 42)⟩,Z3614⟩,⟨⟨(R u65 Z422 65),(R Z5406 u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z6789,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,(R Z2690 u60 60),Z3877⟩,⟨⟨(R u15 Z710 15),(R Z5694 u120 120),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u117 Z1905 117),Z7112,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2914 57),(R Z4307 u126 126)⟩,⟨⟨(R u68 Z1015 68),Z6050,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2079 u120 120),(R (R Z7392 u47 47) u77 77),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R (R Z3182 u30 30) u64 64),(R Z4645 u127 127)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z5171 u86 86) u127 127),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1349,Z6478,Z1349,Z1349⟩,(R u128 (R u112 Z2488 112) 128),Z3710⟩,⟨⟨Z529,Z5475,Z529,Z529⟩,⟨Z1750,Z6905,Z1750,Z1750⟩,(R u53 Z2732 53),(R Z4134 u86 86)⟩,⟨⟨Z885,(R (R Z5749 u120 120) u127 127),Z885,Z885⟩,⟨Z1945,(R (R Z7185 u47 47) u77 77),Z1945,Z1945⟩,(R u121 Z2939 121),(R Z4364 u126 126)⟩,⟨⟨(R Z1097 u30 30),Z6150,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u42 Z2151 42),(R Z7483 u47 47),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3351,(R Z4704 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5071 u86 86) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1182,(R (R Z6254 u30 30) u77 77),Z1182,Z1182⟩,⟨Z2238,(R Z7656 u31 31),Z2238,Z2238⟩,Z3498⟩,⟨⟨(R Z332 u79 79),(R Z5234 u127 127),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1418 u60 60),(R (R Z6590 u31 31) u47 47),(R Z1418 u60 60),(R Z1418 u60 60)⟩,Z2560,Z3787⟩,⟨⟨(R u68 Z586 68),(R Z5528 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1818,(R Z6943 u47 47),Z1818,Z1818⟩,(R u53 Z2759 53),(R (R Z4188 u86 86) u127 127)⟩,⟨⟨Z944,(R (R Z5837 u126 126) u127 127),Z944,Z944⟩,⟨Z2007,Z7267,Z2007,Z2007⟩,(R u57 Z3013 57),(R Z4508 u126 126)⟩⟩,⟨⟨⟨Z88,(R (R Z5101 u86 86) u127 127),Z88,Z88⟩,⟨(R u57 Z1242 57),Z6326,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2322,(R (R Z7739 u30 30) u31 31),Z2322,Z2322⟩,Z3582⟩,⟨⟨(R u68 Z367 68),Z5328,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1497 u77 77),(R Z6662 u47 47),(R Z1497 u77 77),(R Z1497 u77 77)⟩,Z2639,Z3833⟩,⟨⟨(R u78 Z694 78),(R Z5579 u126 126),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u68 Z1859 68),Z7038,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2821 53),(R Z4251 u127 127)⟩,⟨⟨(R u4 Z986 4),(R Z5994 u31 31),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2046,(R (R Z7334 u31 31) u77 77),Z2046,Z2046⟩,(R u128 (R u124 Z3097 124) 128),(R Z4614 u126 126)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5146 u86 86) u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1317,Z6426,Z1317,Z1317⟩,⟨(R u78 Z2383 78),(R Z7824 u47 47),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3619⟩,⟨⟨Z440,(R (R Z5417 u126 126) u127 127),Z440,Z440⟩,⟨(R u1 Z1663 1),Z6824,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u124 Z2706 124),Z3881⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),(R (R Z5704 u120 120) u127 127),(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R u117 Z1913 117),(R Z7137 u31 31),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2920 57),(R Z4311 u127 127)⟩,⟨⟨(R u53 Z1030 53),Z6074,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u57 Z2095 57),Z7430,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3233 u31 31) u64 64),(R Z4678 u120 120)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5182 u86 86) u127 127),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1367 u31 31),(R Z6494 u30 30),(R Z1367 u31 31),(R Z1367 u31 31)⟩,(R u128 (R u112 Z2494 112) 128),Z3729⟩,⟨⟨(R Z544 u79 79),Z5482,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1763 u106 106),Z6911,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2738 117),(R Z4156 u86 86)⟩,⟨⟨Z899,(R Z5795 u127 127),Z899,Z899⟩,⟨Z1961,Z7195,Z1961,Z1961⟩,(R u121 Z2944 121),Z4378⟩,⟨⟨(R Z1101 u30 30),Z6174,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u42 Z2157 42),Z7507,(R u42 Z2157 42),(R u42 Z2157 42)⟩,Z3357,(R (R Z4714 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5084 u86 86) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1197 32),(R Z6274 u77 77),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u42 Z2246 42),Z7663,(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3530⟩,⟨⟨(R u4 Z339 4),(R Z5267 u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u124 Z1436 124),Z6610,(R u124 Z1436 124),(R u124 Z1436 124)⟩,Z2582,Z3801⟩,⟨⟨(R u15 Z611 15),(R Z5540 u126 126),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u4 Z1828 4),(R Z6997 u30 30),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2763 53),Z4196⟩,⟨⟨Z958,(R (R Z5859 u120 120) u127 127),Z958,Z958⟩,⟨Z2014,(R Z7280 u47 47),Z2014,Z2014⟩,(R u124 (R u121 Z3028 121) 124),Z4536⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5111 u86 86) u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 Z1268 121),Z6342,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2344 u77 77),(R Z7772 u31 31),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3587⟩,⟨⟨(R u68 Z377 68),(R Z5371 u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),Z6682,(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,Z2663,Z3854⟩,⟨⟨(R u78 Z698 78),(R Z5661 u126 126),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1871,(R Z7056 u77 77),Z1871,Z1871⟩,(R u117 Z2848 117),Z4268⟩,⟨⟨(R u68 Z999 68),Z6010,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2054 u48 48),(R (R (R Z7359 u30 30) u47 47) u77 77),(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4620 u127 127)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5160 u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1330,(R Z6454 u30 30),Z1330,Z1330⟩,⟨(R u112 Z2432 112),(R Z7837 u47 47),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3671⟩,⟨⟨(R u78 Z472 78),Z5448,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u65 Z1694 65),(R Z6860 u47 47),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2722 53),Z3885⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z5723 u126 126),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1926,(R Z7155 u47 47),Z1926,Z1926⟩,(R u57 Z2928 57),Z4340⟩,⟨⟨(R u53 Z1038 53),Z6094,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2125 121),(R (R Z7458 u31 31) u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3317,(R Z4687 u126 126)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R (R (R Z5188 u86 86) u120 120) u126 126),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1375,Z6518,Z1375,Z1375⟩,(R u112 Z2498 112),Z3738⟩,⟨⟨(R u4 Z554 4),Z5494,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1776,(R (R Z6923 u31 31) u77 77),Z1776,Z1776⟩,(R u117 Z2744 117),(R Z4170 u86 86)⟩,⟨⟨Z914,(R (R Z5812 u120 120) u126 126),Z914,Z914⟩,⟨Z1972,(R Z7199 u47 47),Z1972,Z1972⟩,(R u57 (R u42 Z2952 42) 57),(R Z4413 u126 126)⟩,⟨⟨(R Z1150 u31 31),(R Z6194 u30 30),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2198,Z7557,Z2198,Z2198⟩,Z3375,(R (R Z4720 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5090 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1229 u86 86) u96 96),Z6294,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z7679 u47 47),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,Z3539⟩,⟨⟨(R u4 Z346 4),(R Z5290 u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1470 u30 30) u31 31),Z6630,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,Z2608,Z3823⟩,⟨⟨(R u15 Z615 15),(R Z5557 u126 126),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u4 Z1836 4),Z7012,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2807 53),Z4229⟩,⟨⟨Z967,(R (R Z5868 u126 126) u127 127),Z967,Z967⟩,⟨Z2026,(R Z7295 u77 77),Z2026,Z2026⟩,(R u121 Z3041 121),(R Z4550 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5130 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1276 121),(R Z6366 u31 31),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2348,(R Z7787 u31 31),Z2348,Z2348⟩,Z3594⟩,⟨⟨(R u1 Z392 1),(R Z5389 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6742,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,Z2672,Z3873⟩,⟨⟨(R u78 (R Z702 u77 77) 78),(R Z5679 u127 127),(R u78 (R Z702 u77 77) 78),(R u78 (R Z702 u77 77) 78)⟩,⟨(R u53 Z1888 53),Z7083,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R Z2880 u64 64),Z4294⟩,⟨⟨(R u68 Z1008 68),Z6034,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u112 Z2061 112),(R Z7373 u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u121 (R u117 Z3149 117) 121),(R Z4636 u120 120)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5166 u86 86),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1338,Z6466,Z1338,Z1338⟩,(R u112 Z2484 112),Z3689⟩,⟨⟨(R u15 Z500 15),Z5458,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u42 Z1717 42),(R Z6885 u77 77),(R u42 Z1717 42),(R u42 Z1717 42)⟩,(R u53 Z2726 53),(R Z4124 u86 86)⟩,⟨⟨(R u65 Z840 65),(R Z5741 u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,(R Z7180 u77 77),Z1937,Z1937⟩,(R u121 Z2934 121),(R Z4354 u120 120)⟩,⟨⟨(R u117 Z1065 117),(R Z6130 u30 30),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u42 Z2143 42),Z7475,(R u42 Z2143 42),(R u42 Z2143 42)⟩,Z3335,(R Z4696 u120 120)⟩⟩,⟨⟨⟨Z281,(R Z5204 u120 120),Z281,Z281⟩,⟨Z1391,(R Z6542 u30 30),Z1391,Z1391⟩,(R u57 (R u53 Z2512 53) 57),Z3756⟩,⟨⟨(R u4 Z561 4),(R Z5499 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1790,(R Z6928 u77 77),Z1790,Z1790⟩,(R u117 Z2751 117),(R (R Z4175 u86 86) u120 120)⟩,⟨⟨Z918,(R Z5824 u120 120),Z918,Z918⟩,⟨Z1976,Z7232,Z1976,Z1976⟩,(R u57 (R u42 Z2956 42) 57),(R Z4417 u127 127)⟩,⟨⟨(R Z1155 u31 31),Z6214,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2224,(R (R Z7602 u31 31) u47 47),Z2224,Z2224⟩,Z3384,(R (R Z4732 u126 126) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5064 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1172,(R Z6242 u77 77),Z1172,Z1172⟩,⟨Z2234,(R Z7652 u31 31),Z2234,Z2234⟩,Z3467⟩,⟨⟨Z323,Z5227,Z323,Z323⟩,⟨(R u32 Z1400 32),(R Z6578 u31 31),(R u32 Z1400 32),(R u32 Z1400 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3780⟩,⟨⟨(R u68 Z577 68),Z5524,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1814,Z6939,Z1814,Z1814⟩,(R u53 Z2756 53),(R (R Z4184 u86 86) u126 126)⟩,⟨⟨Z938,(R Z5831 u127 127),Z938,Z938⟩,⟨Z2000,(R (R Z7254 u30 30) u47 47),Z2000,Z2000⟩,(R u57 Z3010 57),(R Z4505 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5097 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z6314 u31 31),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R Z2318 u47 47),(R (R Z7733 u30 30) u31 31),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3566⟩,⟨⟨(R u68 Z361 68),(R (R Z5309 u120 120) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1475,Z6646,Z1475,Z1475⟩,Z2623,Z3830⟩,⟨⟨(R u78 Z691 78),(R Z5565 u127 127),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u68 Z1853 68),Z7029,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2818 53),(R Z4240 u120 120)⟩,⟨⟨(R u4 Z980 4),Z5974,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2036,(R Z7303 u77 77),Z2036,Z2036⟩,(R u128 (R u124 Z3091 124) 128),Z4599⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5140 u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1310 u30 30),Z6402,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R Z2372 u14 14) u48 48),(R Z7805 u47 47),(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,Z3615⟩,⟨⟨(R u65 Z427 65),(R Z5410 u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z6794,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,(R u124 Z2694 124),Z3878⟩,⟨⟨(R u15 Z716 15),(R Z5696 u126 126),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u117 Z1907 117),Z7113,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2916 57),(R Z4308 u126 126)⟩,⟨⟨(R u68 Z1016 68),Z6054,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2083,(R (R Z7395 u47 47) u77 77),Z2083,Z2083⟩,(R Z3183 u30 30),(R Z4646 u127 127)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z5178 u86 86),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1355,(R Z6481 u47 47),Z1355,Z1355⟩,(R u112 Z2489 112),Z3712⟩,⟨⟨(R Z540 u79 79),Z5476,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1760 u106 106),(R Z6908 u31 31),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2735 53),(R Z4142 u86 86)⟩,⟨⟨Z887,(R (R Z5752 u126 126) u127 127),Z887,Z887⟩,⟨Z1948,Z7190,Z1948,Z1948⟩,(R u121 Z2940 121),(R Z4366 u127 127)⟩,⟨⟨(R Z1098 u30 30),Z6154,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u42 Z2152 42),(R Z7486 u47 47),(R u42 Z2152 42),(R u42 Z2152 42)⟩,Z3352,(R Z4706 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5072 u86 86) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u32 Z1184 32),(R (R Z6258 u31 31) u77 77),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2239,(R (R Z7657 u31 31) u47 47),Z2239,Z2239⟩,Z3505⟩,⟨⟨(R Z333 u79 79),(R Z5254 u120 120),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u124 Z1424 124),(R Z6594 u31 31),(R u124 Z1424 124),(R u124 Z1424 124)⟩,Z2575,Z3789⟩,⟨⟨(R u68 Z587 68),(R Z5530 u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1822 4),Z6944,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2760 53),Z4190⟩,⟨⟨Z945,(R Z5853 u120 120),Z945,Z945⟩,⟨Z2008,Z7268,Z2008,Z2008⟩,(R u57 Z3014 57),(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5103 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u57 Z1248 57),Z6330,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2326,(R Z7755 u30 30),Z2326,Z2326⟩,Z3583⟩,⟨⟨(R u68 Z371 68),(R Z5361 u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1498 u77 77),Z6666,(R Z1498 u77 77),(R Z1498 u77 77)⟩,Z2649,Z3835⟩,⟨⟨(R u78 Z695 78),(R (R Z5582 u120 120) u126 126),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u68 Z1860 68),Z7045,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2822 53),Z4254⟩,⟨⟨(R u4 Z987 4),Z5998,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2051 u48 48),(R Z7337 u77 77),(R Z2051 u48 48),(R Z2051 u48 48)⟩,(R u124 Z3098 124),(R Z4615 u126 126)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5147 u86 86) u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1325,Z6430,Z1325,Z1325⟩,⟨(R u112 (R u78 Z2389 78) 112),Z7825,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3620⟩,⟨⟨(R u42 Z450 42),Z5419,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1680,Z6825,Z1680,Z1680⟩,(R u124 Z2707 124),Z3882⟩,⟨⟨Z758,(R (R Z5707 u126 126) u127 127),Z758,Z758⟩,⟨(R u117 Z1914 117),(R Z7140 u31 31),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2921 57),(R Z4312 u127 127)⟩,⟨⟨(R u53 Z1032 53),Z6078,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u57 Z2100 57),(R Z7431 u47 47),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z4680 u120 120)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5183 u86 86) u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1370,Z6502,Z1370,Z1370⟩,(R u112 Z2495 112),Z3733⟩,⟨⟨(R Z545 u79 79),(R Z5484 u120 120),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1764 u106 106),Z6913,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u117 Z2740 117),(R Z4160 u86 86)⟩,⟨⟨Z905,Z5802,Z905,Z905⟩,⟨Z1966,Z7196,Z1966,Z1966⟩,(R u121 Z2945 121),Z4386⟩,⟨⟨(R Z1102 u30 30),Z6182,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u42 Z2159 42),Z7508,(R u42 Z2159 42),(R u42 Z2159 42)⟩,Z3359,(R (R Z4715 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5086 u86 86) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1200 32),(R Z6278 u77 77),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z7664 u47 47),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3531⟩,⟨⟨(R u4 Z340 4),Z5280,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1441 u96 96),Z6614,(R Z1441 u96 96),(R Z1441 u96 96)⟩,Z2585,Z3803⟩,⟨⟨(R u15 Z612 15),(R Z5541 u127 127),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u4 Z1831 4),(R (R Z6998 u30 30) u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2785 117),Z4198⟩,⟨⟨Z961,(R (R Z5862 u126 126) u127 127),Z961,Z961⟩,⟨Z2021,Z7285,Z2021,Z2021⟩,(R u124 (R u121 Z3029 121) 124),(R Z4538 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5113 u86 86) u126 126),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 Z1270 121),Z6350,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2345 u77 77),(R (R Z7779 u31 31) u47 47),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3589⟩,⟨⟨(R u68 Z379 68),(R Z5372 u127 127),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1590,Z6694,Z1590,Z1590⟩,Z2665,Z3861⟩,⟨⟨(R u78 (R Z699 u77 77) 78),Z5675,(R u78 (R Z699 u77 77) 78),(R u78 (R Z699 u77 77) 78)⟩,⟨(R u53 Z1874 53),(R Z7060 u77 77),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R (R Z2857 u120 120) u127 127),Z4290⟩,⟨⟨(R u68 Z1002 68),Z6014,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2055 u48 48),(R (R (R Z7367 u31 31) u47 47) u77 77),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u57 (R u53 Z3122 53) 57),Z4626⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5161 u86 86) u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1331,(R Z6457 u31 31),Z1331,Z1331⟩,Z2438,Z3675⟩,⟨⟨(R u78 Z478 78),(R Z5450 u120 120),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u65 Z1698 65),(R Z6871 u47 47),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2723 53),Z3886⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z5728 u120 120),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1928,(R Z7160 u47 47),Z1928,Z1928⟩,(R u57 Z2929 57),Z4346⟩,⟨⟨(R u53 Z1041 53),(R Z6106 u77 77),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 Z2126 121),Z7462,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3319,(R Z4688 u126 126)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R (R Z5189 u86 86) u120 120) u127 127),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1377,(R Z6522 u47 47),Z1377,Z1377⟩,(R u128 (R u112 Z2499 112) 128),Z3739⟩,⟨⟨(R u4 Z555 4),(R Z5495 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1777,(R Z6924 u77 77),Z1777,Z1777⟩,(R u117 Z2745 117),(R Z4172 u86 86)⟩,⟨⟨(R Z915 u86 86),(R (R Z5813 u120 120) u127 127),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1973,Z7200,Z1973,Z1973⟩,(R u57 Z2953 57),(R Z4414 u126 126)⟩,⟨⟨(R Z1151 u31 31),(R Z6198 u31 31),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2210 u47 47),Z7562,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3378,(R (R Z4729 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5091 u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),Z6298,(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u124 (R u112 Z2287 112) 124),Z7680,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,Z3540⟩,⟨⟨(R u4 Z347 4),(R Z5291 u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1471 u30 30) u31 31),Z6634,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,Z2609,Z3826⟩,⟨⟨Z618,(R Z5558 u127 127),Z618,Z618⟩,⟨(R u4 Z1837 4),(R Z7013 u47 47),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2808 53),Z4230⟩,⟨⟨Z970,(R (R (R Z5871 u120 120) u126 126) u127 127),Z970,Z970⟩,⟨Z2027,(R (R Z7298 u31 31) u77 77),Z2027,Z2027⟩,(R u128 (R u124 Z3083 124) 128),(R Z4551 u127 127)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5134 u86 86) u120 120),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1279 121),Z6370,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2353 42),(R (R Z7788 u31 31) u47 47),(R u42 Z2353 42),(R u42 Z2353 42)⟩,Z3595⟩,⟨⟨(R u1 Z398 1),(R Z5393 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z6781,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,Z2673,Z3874⟩,⟨⟨(R u78 (R Z703 u77 77) 78),(R Z5683 u120 120),(R u78 (R Z703 u77 77) 78),(R u78 (R Z703 u77 77) 78)⟩,⟨(R u53 Z1891 53),Z7091,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R Z2881 u64 64),(R Z4298 u120 120)⟩,⟨⟨(R u68 Z1010 68),(R Z6038 u77 77),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u112 Z2065 112),(R Z7377 u77 77),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3179 u64 64),(R Z4642 u126 126)⟩⟩,⟨⟨⟨Z175,(R Z5167 u86 86),Z175,Z175⟩,⟨Z1339,Z6470,Z1339,Z1339⟩,(R u112 Z2485 112),Z3690⟩,⟨⟨(R u15 Z506 15),(R Z5460 u120 120),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u42 Z1720 42),Z6886,(R u42 Z1720 42),(R u42 Z1720 42)⟩,(R u53 Z2728 53),(R Z4126 u86 86)⟩,⟨⟨Z859,(R Z5743 u120 120),Z859,Z859⟩,⟨Z1938,(R Z7181 u77 77),Z1938,Z1938⟩,(R u121 Z2936 121),(R Z4356 u120 120)⟩,⟨⟨(R u117 Z1067 117),(R Z6134 u31 31),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u42 Z2147 42),(R Z7476 u47 47),(R u42 Z2147 42),(R u42 Z2147 42)⟩,Z3337,(R Z4701 u126 126)⟩⟩,⟨⟨⟨(R u15 Z289 15),(R Z5206 u126 126),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1393,(R Z6550 u30 30),Z1393,Z1393⟩,(R u57 (R u53 Z2518 53) 57),Z3763⟩,⟨⟨(R u4 Z563 4),(R Z5501 u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1794,(R (R Z6929 u47 47) u77 77),Z1794,Z1794⟩,(R u117 Z2752 117),(R (R Z4176 u86 86) u120 120)⟩,⟨⟨Z922,(R Z5826 u126 126),Z922,Z922⟩,⟨Z1977,Z7233,Z1977,Z1977⟩,(R u124 (R u121 Z2974 121) 124),(R Z4418 u127 127)⟩,⟨⟨Z1157,Z6218,Z1157,Z1157⟩,⟨Z2226,Z7625,Z2226,Z2226⟩,Z3412,(R Z5057 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z5067 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1177,(R Z6246 u77 77),Z1177,Z1177⟩,⟨Z2236,(R Z7654 u31 31),Z2236,Z2236⟩,Z3489⟩,⟨⟨(R Z328 u79 79),(R Z5231 u120 120),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u32 Z1405 32),(R Z6582 u31 31),(R u32 Z1405 32),(R u32 Z1405 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3783⟩,⟨⟨(R u68 Z580 68),Z5526,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1815,Z6940,Z1815,Z1815⟩,(R u53 Z2757 53),(R (R Z4186 u86 86) u127 127)⟩,⟨⟨Z940,(R (R Z5833 u120 120) u126 126),Z940,Z940⟩,⟨(R Z2001 u47 47),(R Z7261 u31 31),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u57 Z3011 57),(R Z4506 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5098 u86 86) u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1235,Z6318,Z1235,Z1235⟩,⟨Z2320,(R (R Z7737 u30 30) u31 31),Z2320,Z2320⟩,Z3570⟩,⟨⟨(R u68 Z365 68),(R (R Z5312 u126 126) u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1495,Z6654,Z1495,Z1495⟩,Z2634,Z3831⟩,⟨⟨(R u78 Z692 78),(R Z5575 u126 126),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u68 Z1854 68),(R Z7031 u47 47),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2819 53),(R Z4246 u126 126)⟩,⟨⟨(R u4 Z982 4),Z5982,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2040,(R (R Z7304 u47 47) u77 77),Z2040,Z2040⟩,(R u128 (R u124 Z3095 124) 128),Z4604⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5142 u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1311 u30 30),Z6418,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u112 Z2376 112),(R Z7812 u47 47),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3616⟩,⟨⟨(R u65 Z428 65),(R (R Z5413 u120 120) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z6821,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,(R u124 Z2700 124),Z3879⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R Z5700 u126 126),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R u117 Z1909 117),Z7114,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2917 57),(R Z4309 u127 127)⟩,⟨⟨Z1023,(R Z6062 u30 30),Z1023,Z1023⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z7425 u31 31),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R (R Z3184 u30 30) u64 64),(R Z4647 u127 127)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5179 u86 86) u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1363 u31 31),(R Z6482 u47 47),(R Z1363 u31 31),(R Z1363 u31 31)⟩,(R u128 (R u112 Z2490 112) 128),Z3719⟩,⟨⟨(R Z541 u79 79),(R Z5477 u120 120),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1761,Z6909,Z1761,Z1761⟩,(R u53 Z2736 53),(R Z4144 u86 86)⟩,⟨⟨Z888,(R Z5792 u120 120),Z888,Z888⟩,⟨Z1949,(R Z7193 u31 31),Z1949,Z1949⟩,(R u121 Z2942 121),(R Z4367 u127 127)⟩,⟨⟨Z1099,(R Z6158 u47 47),Z1099,Z1099⟩,⟨(R u42 Z2153 42),(R Z7502 u30 30),(R u42 Z2153 42),(R u42 Z2153 42)⟩,Z3353,(R Z4708 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5073 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1186,(R Z6262 u77 77),Z1186,Z1186⟩,⟨Z2240,Z7661,Z2240,Z2240⟩,Z3506⟩,⟨⟨Z334,(R Z5256 u126 126),Z334,Z334⟩,⟨(R u124 Z1429 124),Z6602,(R u124 Z1429 124),(R u124 Z1429 124)⟩,Z2576,Z3799⟩,⟨⟨(R u68 Z589 68),(R Z5531 u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u4 Z1825 4),(R Z6973 u31 31),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2761 53),Z4192⟩,⟨⟨Z954,(R Z5855 u126 126),Z954,Z954⟩,⟨Z2010,(R Z7275 u47 47),Z2010,Z2010⟩,(R u57 Z3015 57),Z4520⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5109 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u57 Z1253 57),Z6334,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2332,(R (R Z7763 u30 30) u47 47),Z2332,Z2332⟩,Z3585⟩,⟨⟨(R u68 Z372 68),(R Z5362 u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1499 u77 77),Z6674,(R Z1499 u77 77),(R Z1499 u77 77)⟩,Z2660,Z3837⟩,⟨⟨(R u78 Z696 78),(R (R Z5583 u120 120) u127 127),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u68 Z1863 68),Z7048,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2844 117),Z4258⟩,⟨⟨(R u4 Z989 4),Z6002,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2052 u48 48),(R Z7339 u77 77),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u124 Z3102 124),(R Z4616 u126 126)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5157 u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1326,Z6442,Z1326,Z1326⟩,⟨(R u112 Z2428 112),(R Z7827 u47 47),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3627⟩,⟨⟨(R u42 Z456 42),(R Z5429 u126 126),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u65 Z1689 65),(R (R Z6839 u30 30) u31 31),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2715 u120 120),Z3883⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5720,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u117 Z1917 117),(R Z7141 u31 31),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2922 57),Z4314⟩,⟨⟨(R u53 Z1033 53),Z6082,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u121 Z2121 121),(R Z7449 u30 30),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z4685 u126 126)⟩⟩,⟨⟨⟨(R Z225 u77 77),(R (R Z5185 u86 86) u126 126),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1372,Z6510,Z1372,Z1372⟩,(R u128 (R u112 Z2496 112) 128),Z3735⟩,⟨⟨(R u4 Z548 4),(R Z5486 u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1765,(R Z6914 u47 47),Z1765,Z1765⟩,(R u117 Z2741 117),(R Z4166 u86 86)⟩,⟨⟨(R Z911 u86 86),(R Z5805 u126 126),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1968,Z7197,Z1968,Z1968⟩,Z2946,Z4398⟩,⟨⟨Z1129,Z6186,Z1129,Z1129⟩,⟨(R u42 Z2161 42),Z7518,(R u42 Z2161 42),(R u42 Z2161 42)⟩,Z3372,(R (R Z4716 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5087 u86 86) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u32 Z1202 32),(R (R Z6282 u47 47) u77 77),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u124 (R u112 Z2274 112) 124),Z7673,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,Z3534⟩,⟨⟨(R u4 Z341 4),(R Z5281 u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1447,(R Z6618 u47 47),Z1447,Z1447⟩,Z2599,Z3806⟩,⟨⟨(R u15 Z613 15),Z5554,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u4 Z1833 4),(R (R Z7006 u31 31) u47 47),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R (R (R Z2805 u86 86) u120 120) u126 126),Z4206⟩,⟨⟨Z964,(R (R Z5864 u120 120) u126 126),Z964,Z964⟩,⟨Z2024,(R Z7287 u47 47),Z2024,Z2024⟩,(R u121 Z3039 121),(R Z4540 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5114 u86 86) u127 127),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1271 121),Z6354,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2346 u77 77),(R Z7783 u31 31),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3591⟩,⟨⟨Z387,Z5384,Z387,Z387⟩,⟨(R (R Z1600 u79 79) u96 96),Z6733,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,Z2666,Z3866⟩,⟨⟨(R u78 (R Z700 u77 77) 78),(R Z5676 u120 120),(R u78 (R Z700 u77 77) 78),(R u78 (R Z700 u77 77) 78)⟩,⟨(R u53 Z1879 53),Z7076,(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2865,Z4292⟩,⟨⟨(R u68 Z1004 68),(R Z6018 u47 47),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2056 u48 48),(R Z7371 u77 77),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u57 (R u53 Z3123 53) 57),Z4628⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5163 u86 86) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1336,(R Z6458 u31 31),Z1336,Z1336⟩,(R (R Z2453 u79 79) u127 127),Z3684⟩,⟨⟨(R Z490 u106 106),(R Z5452 u126 126),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u65 Z1700 65),(R Z6878 u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2724 53),Z3907⟩,⟨⟨(R u1 Z814 1),(R Z5730 u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1933,(R Z7176 u77 77),Z1933,Z1933⟩,(R u121 Z2932 121),Z4349⟩,⟨⟨(R u117 Z1062 117),Z6110,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2128 121),Z7464,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3325,(R Z4690 u127 127)⟩⟩,⟨⟨⟨(R u78 Z263 78),(R (R (R Z5192 u86 86) u126 126) u127 127),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1389,(R (R Z6534 u30 30) u31 31),Z1389,Z1389⟩,(R u128 (R u112 Z2500 112) 128),Z3741⟩,⟨⟨(R u4 Z557 4),(R Z5497 u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1779,(R Z6925 u77 77),Z1779,Z1779⟩,(R u117 Z2747 117),(R (R Z4173 u86 86) u120 120)⟩,⟨⟨(R Z916 u86 86),(R (R Z5816 u126 126) u127 127),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1974,(R Z7228 u30 30),Z1974,Z1974⟩,(R u57 (R u42 Z2954 42) 57),(R Z4415 u126 126)⟩,⟨⟨(R Z1153 u31 31),Z6202,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2212 u47 47),(R Z7568 u30 30),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3380,(R (R Z4730 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5093 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1231 u86 86) u120 120),Z6302,(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2295,(R Z7682 u47 47),Z2295,Z2295⟩,Z3543⟩,⟨⟨(R u4 Z351 4),(R Z5301 u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1472 u30 30),Z6638,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2610,Z3827⟩,⟨⟨Z619,Z5561,Z619,Z619⟩,⟨(R u4 Z1838 4),(R Z7019 u47 47),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2809 53),Z4231⟩,⟨⟨(R u4 Z973 4),Z5954,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2028,(R Z7299 u77 77),Z2028,Z2028⟩,(R u128 (R u124 Z3084 124) 128),(R Z4552 u127 127)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5136 u86 86) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1280 121),Z6378,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2354 42),(R (R Z7791 u31 31) u47 47),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3596⟩,⟨⟨(R u65 Z415 65),(R Z5395 u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z6785,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,Z2678,Z3875⟩,⟨⟨(R u15 Z706 15),(R Z5685 u126 126),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u117 Z1900 117),(R Z7109 u31 31),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R Z2883 u64 64),(R Z4300 u120 120)⟩,⟨⟨(R u68 Z1012 68),Z6042,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u112 Z2067 112),(R Z7384 u77 77),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3180 u30 30) u64 64),(R Z4643 u126 126)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5168 u86 86) u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1341,Z6474,Z1341,Z1341⟩,(R u128 (R u112 Z2486 112) 128),Z3691⟩,⟨⟨(R u15 Z512 15),(R Z5462 u126 126),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u42 Z1729 42),Z6893,(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u53 Z2729 53),(R Z4130 u86 86)⟩,⟨⟨Z864,(R Z5745 u126 126),Z864,Z864⟩,⟨Z1939,(R Z7182 u77 77),Z1939,Z1939⟩,(R u121 Z2937 121),(R Z4362 u126 126)⟩,⟨⟨(R u117 Z1069 117),Z6138,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u42 Z2148 42),Z7477,(R u42 Z2148 42),(R u42 Z2148 42)⟩,Z3339,(R Z4702 u126 126)⟩⟩,⟨⟨⟨(R u15 Z301 15),(R Z5207 u127 127),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1394,(R Z6554 u30 30),Z1394,Z1394⟩,(R u57 (R u53 Z2524 53) 57),Z3775⟩,⟨⟨(R u4 Z564 4),(R (R Z5504 u120 120) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1796,Z6934,Z1796,Z1796⟩,Z2753,(R (R Z4181 u86 86) u126 126)⟩,⟨⟨Z924,(R Z5827 u127 127),Z924,Z924⟩,⟨Z1981,Z7234,Z1981,Z1981⟩,(R u124 (R u121 Z2976 121) 124),(R Z4419 u127 127)⟩,⟨⟨Z1160,(R Z6222 u47 47),Z1160,Z1160⟩,⟨Z2228,(R Z7633 u30 30),Z2228,Z2228⟩,Z3417,(R Z5058 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20322 ok20322)
