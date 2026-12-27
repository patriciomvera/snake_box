import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s30857 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506557) (lf 90117) (lf 90117)) (node (lf 15637881001) (lf 8412724202890844700724) (lf 15637881001) (lf 15637881001)) (node (lf 62128917192777) (lf 1130511269615927332) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980484325) (lf 7969930276531855818784) (lf 16980484325) (lf 16980484325))) (node (node (lf 9597722763) (lf 123151745204231) (lf 9597722763) (lf 9597722763)) (node (lf 16174686381) (lf 8486466146488078221370) (lf 16174686381) (lf 16174686381)) (node (lf 6510288969) (lf 1022435876628267088) (lf 6510288969) (lf 6510288969)) (node (lf 974951) (lf 972878680487854136) (lf 974951) (lf 974951))) (node (node (lf 84023517546404981246148614) (lf 1117012562409111559) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11511308765289616048152) (lf 8412724223781565628506) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332555735073) (lf 8117288046444081840142) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227925) (lf 14899871824) (lf 3227925) (lf 3227925))) (node (node (lf 6509830169) (lf 8855274919476792344620) (lf 6509830169) (lf 6509830169)) (node (lf 56630687948871) (lf 16845488142) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738633) (lf 8117288050842128351254) (lf 66527500738633) (lf 66527500738633)) (lf 3244369))) (node (node (node (lf 1335443) (lf 837764097616855084) (lf 1335443) (lf 1335443)) (node (lf 33538124898341) (lf 981886979388424246) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107619411) (lf 15235072038) (lf 6107619411) (lf 6107619411)) (node (lf 62129454063665) (lf 7969822192339821985828) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5301739535) (lf 102263641718842) (lf 5301739535) (lf 5301739535)) (node (lf 3959840787) (lf 8855464078357723643962) (lf 3959840787) (lf 3959840787)) (node (lf 1117012018962432152) (lf 1044959922884509788) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905775456473) (lf 882809985133166652) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10268893333) (lf 1035953267681312868) (lf 10268893333) (lf 10268893333)) (node (lf 105015911211163) (lf 9150612004428334268512) (lf 105015911211163) (lf 105015911211163)) (node (lf 1013431976714764496) (lf 114358739402766) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3227941)) (node (node (lf 12013854883) (lf 9150566939844758159404) (lf 12013854883) (lf 12013854883)) (node (lf 7047028805) (lf 1022401787874983958) (lf 7047028805) (lf 7047028805)) (node (lf 136904835899561) (lf 8117459187627968741398) (lf 136904835899561) (lf 136904835899561)) (lf 3539291))) (node (node (node (lf 319495) (lf 1116987274514333740) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 1117010363385823286) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531274456747098180) (lf 138003608961080) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 974899) (lf 114360215797796) (lf 974899) (lf 974899))) (node (node (lf 10805715087) (lf 117656804573262) (lf 10805715087) (lf 10805715087)) (node (lf 33538661720085) (lf 1117012562409111630) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610245001371) (lf 999889286625263628) (lf 122610245001371) (lf 122610245001371)) (node (lf 208915598770236) (lf 8117450202418946539582) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 12550627467) (lf 1135033558256893957) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 9298276037806919712880) (lf 516155) (lf 516155)) (node (lf 57731139018789) (lf 738671706776043540) (lf 57731139018789) (lf 57731139018789)) (lf 3424565)) (node (node (lf 8412526037914533249156) (lf 98961281433652) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 647243) (lf 1022405086678351898) (lf 647243) (lf 647243)) (node (lf 811083) (lf 7674638252865355120666) (lf 811083) (lf 811083)) (lf 3457383))) (node (node (node (lf 1646727) (lf 1035926879268028468) (lf 1646727) (lf 1646727)) (node (lf 16040583335) (lf 1080990361923141686) (lf 16040583335) (lf 16040583335)) (node (lf 122610110881943) (lf 1022435875420307518) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056371) (lf 14899527718) (lf 2056371) (lf 2056371))) (node (node (lf 10403094675) (lf 1080981567373705302) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930803) (lf 8855419057754612645974) (lf 34638441930803) (lf 34638441930803)) (node (lf 1024093) (lf 999920072951300108) (lf 1024093) (lf 1024093)) (node (lf 3416479) (lf 118760409858116) (lf 3416479) (lf 3416479))) (node (node (lf 120957017735316) (lf 9150395803058917769260) (lf 120957017735316) (lf 120957017735316)) (node (lf 13624713411) (lf 1044959917515800588) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 999906879348441108) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522875)) (node (node (lf 7046766631) (lf 9297996781644673400884) (lf 7046766631) (lf 7046766631)) (node (lf 12249124504285802430476) (lf 1022425977802244128) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1663147) (lf 999890387479085088) (lf 1663147) (lf 1663147)) (lf 3473779)))) (node (node (node (node (lf 548899) (lf 3441023) (lf 548899) (lf 548899)) (node (lf 3959775243) (lf 8486529193584326639668) (lf 3959775243) (lf 3959775243)) (node (lf 132506252353681) (lf 15235055652) (lf 132506252353681) (lf 132506252353681)) (node (lf 1957999) (lf 118757993938976) (lf 1957999) (lf 1957999))) (node (node (lf 10403045515) (lf 126452763508790) (lf 10403045515) (lf 10403045515)) (node (lf 11879686313) (lf 8265123232001670463546) (lf 11879686313) (lf 11879686313)) (node (lf 8120901657) (lf 1044959922079203408) (lf 8120901657) (lf 8120901657)) (node (lf 7986798647) (lf 8117450199120411656248) (lf 7986798647) (lf 7986798647))) (node (node (lf 117657878806662) (lf 1135026961925505114) (lf 117657878806662) (lf 117657878806662)) (node (lf 16711622825) (lf 9298167939321234718810) (lf 16711622825) (lf 16711622825)) (node (lf 1585320401323098144) (lf 91268994875406) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3162391) (lf 14899937368) (lf 3162391) (lf 3162391))) (node (node (lf 15100813465) (lf 1026915279751987244) (lf 15100813465) (lf 15100813465)) (node (lf 127008023044291) (lf 1022413882368851988) (lf 127008023044291) (lf 127008023044291)) (node (lf 108807751456828358694338600) (lf 91269531746326) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490133))) (node (node (node (lf 1089541) (lf 963864887317676076) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 1116994970222805046) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 1022424879364341808) (lf 14698569923) (lf 14698569923)) (node (lf 132507192074449) (lf 855774093315112996) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1187857) (lf 1008908577555300357) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 9150620990736868098106) (lf 12550824099) (lf 12550824099)) (node (lf 51133398278171) (lf 1859806) (lf 51133398278171) (lf 51133398278171)) (node (lf 136904835801273) (lf 122058944577596) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805780629) (lf 1117018059967332357) (lf 10805780629) (lf 10805780629)) (node (lf 1126002723126591642) (lf 9298194964217533874272) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1013431976446263456) (lf 999920073085517838) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3227943)) (node (node (lf 88253503491431971867082756) (lf 8855446056262632734764) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512069) (lf 1022418280549646358) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579048063144) (lf 114359276273686) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3440993))) (node (node (node (lf 1368199) (lf 98964972421172) (lf 1368199) (lf 1368199)) (node (lf 1062944631225090188) (lf 1080983764853276726) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531274456746983444) (lf 104460248924220) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 1666396739890462770) (lf 6789194543922755797030) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456909) (lf 126450682937349) (lf 11879456909) (lf 11879456909)) (node (lf 11363464594523139899412) (lf 1117015860944044110) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9224362949183415074970) (lf 7231952416195958210572) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1139548161054703836) (lf 114361960628286) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 981886983751221386) (lf 1117024658043895920) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819308705) (lf 1022405085738827788) (lf 12819308705) (lf 12819308705)) (node (lf 130307766132901) (lf 90169885884436) (lf 130307766132901) (lf 130307766132901)) (lf 3424567)) (node (node (lf 56628540137507) (lf 1026919677798301748) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698504387) (lf 1022435873004388378) (lf 14698504387) (lf 14698504387)) (node (lf 1958125) (lf 10335256602) (lf 1958125) (lf 1958125)) (lf 3391851))) (node (node (node (lf 1646725) (lf 1116991671687872519) (lf 1646725) (lf 1646725)) (node (lf 1071961176731369614) (lf 1135039055815114806) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 122609976533143) (lf 1022425980218163268) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 882802288551755824) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013723795) (lf 1008926169741606919) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 8855446079352376918102) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980386013) (lf 81373390077966) (lf 16980386013) (lf 16980386013)) (node (lf 3383707) (lf 127556503011396) (lf 3383707) (lf 3383707))) (node (node (lf 2214813719) (lf 963864884029079596) (lf 2214813719) (lf 2214813719)) (node (lf 8338874188302428700867) (lf 1022399588314824718) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 114359142055956) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3547567)) (node (node (lf 3825606697) (lf 1116991671688085556) (lf 3825606697) (lf 3825606697)) (node (lf 12322920481182758551566) (lf 124809469231136) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389533805) (lf 101165807632416) (lf 8389533805) (lf 8389533805)) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 9060139013) (lf 1335429) (lf 1335429)) (node (lf 12550774955) (lf 8855473082258443518004) (lf 12550774955) (lf 12550774955)) (node (lf 131956429430928) (lf 124805710315558) (lf 131956429430928) (lf 131956429430928)) (node (lf 909415) (lf 127554087092256) (lf 909415) (lf 909415))) (node (node (lf 7453250302387237781643) (lf 131948911968263) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030833297) (lf 9150566947541339553850) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709622509721) (lf 1022438076188426328) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577781975) (lf 108863999754296) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410071) (lf 1035951068658057312) (lf 3825410071) (lf 3825410071)) (node (lf 33539064487979) (lf 9298185953719744233562) (lf 33539064487979) (lf 33539064487979)) (node (lf 123710025212065) (lf 8117423154432903200782) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326231) (lf 15571075176) (lf 3326231) (lf 3326231))) (node (node (lf 15100813465) (lf 8412679162496524402732) (lf 15100813465) (lf 15100813465)) (node (lf 1035945575462789254) (lf 1130511268542185492) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108608659657) (lf 122055857504278) (lf 128108608659657) (lf 128108608659657)) (lf 3539287))) (node (node (node (lf 565253) (lf 1026915282100977708) (lf 565253) (lf 565253)) (node (lf 90673421238059478307651620) (lf 125351037091894) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973368901) (lf 138003608895536) (lf 5973368901) (lf 5973368901)) (node (lf 1085498367919587536) (lf 11006345252) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5435957263) (lf 1026922978682372154) (lf 5435957263) (lf 5435957263)) (node (lf 31339638579237) (lf 9298276008120105762874) (lf 31339638579237) (lf 31339638579237)) (node (lf 1558296054712582170) (lf 78074720927756) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 9187586568371679461560) (lf 122059749982268) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14563942553) (lf 1135032458745249797) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860077) (lf 8855473108646722584676) (lf 68723570860077) (lf 68723570860077)) (node (lf 843875) (lf 82473304375316) (lf 843875) (lf 843875)) (lf 3375405)) (node (node (lf 99517413499043) (lf 9150611975841031946284) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399365) (lf 990874388038123542) (lf 14027399365) (lf 14027399365)) (node (lf 9150666052578913616040) (lf 14899396630) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3375461))) (node (node (node (lf 335889) (lf 963869285364187188) (lf 335889) (lf 335889)) (node (lf 12819243175) (lf 1035951066443415606) (lf 12819243175) (lf 12819243175)) (node (lf 12618104419557713788998) (lf 124809334456380) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007251) (lf 101166210285606) (lf 2007251) (lf 2007251))) (node (node (lf 14027202705) (lf 136348502523982) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025317) (lf 1135032458745249870) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510321755) (lf 9395732492) (lf 6510321755) (lf 6510321755)) (node (lf 1139548161054703836) (lf 14899724350) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10403094669) (lf 1135043454465704056) (lf 10403094669) (lf 10403094669)) (node (lf 12752191664) (lf 828739303894351884) (lf 12752191664) (lf 12752191664)) (node (lf 9003074085041039229124) (lf 7969822183543728963604) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227961)) (node (node (lf 10847144912192706764806) (lf 1135006070465806388) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 5436383245) (lf 15234973722) (lf 5436383245) (lf 5436383245)) (node (lf 1941675) (lf 114359544709146) (lf 1941675) (lf 1941675)) (lf 3375473))) (node (node (node (lf 1384601) (lf 102263507337270) (lf 1384601) (lf 1384601)) (node (lf 62125695672361) (lf 1008908577555464250) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061571222) (lf 16845930564) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549861) (lf 107763951239216) (lf 16980549861) (lf 16980549861))) (node (node (lf 7748434236364146507923) (lf 1035947767908483077) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 9150611998930776129622) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123160269373654) (lf 8117243010447808053262) (lf 123160269373654) (lf 123160269373654)) (node (lf 3260681) (lf 999920076843614278) (lf 3260681) (lf 3260681))) (node (node (lf 4228128791) (lf 1080958476085542956) (lf 4228128791) (lf 4228128791)) (node (lf 109964384813188) (lf 1022413881966198798) (lf 109964384813188) (lf 109964384813188)) (node (lf 9076870067985174806694) (lf 1044957169273602068) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375437)) (node (node (lf 11879653543) (lf 9150548929844295155764) (lf 11879653543) (lf 11879653543)) (node (lf 6510223439) (lf 15235022880) (lf 6510223439) (lf 6510223439)) (node (lf 893029) (lf 999903581618815008) (lf 893029) (lf 893029)) (lf 3473785)))) (node (node (node (node (lf 1597575) (lf 810742499852582956) (lf 1597575) (lf 1597575)) (node (lf 12550758563) (lf 9298239976024551850036) (lf 12550758563) (lf 12550758563)) (node (lf 712787) (lf 1022435873809694758) (lf 712787) (lf 712787)) (node (lf 1974511) (lf 8560081973902582349860) (lf 1974511) (lf 1974511))) (node (node (lf 11610988683) (lf 138547391594550) (lf 11610988683) (lf 11610988683)) (node (lf 3691421747) (lf 8855446063959214129210) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930329) (lf 14496325720) (lf 136904298930329) (lf 136904298930329)) (node (lf 1693419988264484920) (lf 118759604551736) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 5972893717) (lf 1135030259721961479) (lf 5972893717) (lf 5972893717)) (node (lf 11584834534455803985946) (lf 9298239996915272777818) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123709890961617) (lf 8117450176030667472910) (lf 123709890961617) (lf 123709890961617)) (lf 3244321)) (node (node (lf 2885984291) (lf 8265123224305089069100) (lf 2885984291) (lf 2885984291)) (node (lf 5973286983) (lf 124809469132820) (lf 5973286983) (lf 5973286983)) (node (lf 136904835915977) (lf 104463671476246) (lf 136904835915977) (lf 136904835915977)) (lf 3391835))) (node (node (node (lf 1613957) (lf 1080958476085460997) (lf 1613957) (lf 1613957)) (node (lf 97318390292621) (lf 981902372551442486) (lf 97318390292621) (lf 97318390292621)) (node (lf 6241853509) (lf 124806918275128) (lf 6241853509) (lf 6241853509)) (node (lf 1085498367650955440) (lf 7674728330355460833316) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3288604689) (lf 1080966174210916410) (lf 3288604689) (lf 3288604689)) (node (lf 29140480991253) (lf 1135024762163740750) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610379350219) (lf 82472767504396) (lf 122610379350219) (lf 122610379350219)) (node (lf 2056411) (lf 122060555386940) (lf 2056411) (lf 2056411))) (node (node (lf 3959644171) (lf 1080990363332509798) (lf 3959644171) (lf 3959644171)) (node (lf 1423205656064065580) (lf 9298276031209849946212) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1892579) (lf 8117288049742616723476) (lf 1892579) (lf 1892579)) (lf 3244337)) (node (node (lf 125905692598437) (lf 9150666019036560490540) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638077641) (lf 1044959918186889238) (lf 15638077641) (lf 15638077641)) (node (lf 892971) (lf 999887088541499418) (lf 892971) (lf 892971)) (lf 3506533))) (node (node (node (lf 1106053) (lf 1026919680013271092) (lf 1106053) (lf 1106053)) (node (lf 16040583345) (lf 1035953265466703926) (lf 16040583345) (lf 16040583345)) (node (lf 119311441748167) (lf 2056252) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023635) (lf 108862791794726) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 1008923973335646294) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319124) (lf 1135039055815114830) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8389369947) (lf 8560172032700990390284) (lf 8389369947) (lf 8389369947)) (node (lf 25636487230) (lf 108864805060676) (lf 25636487230) (lf 25636487230))) (node (node (lf 14832378005) (lf 8043591158634331406380) (lf 14832378005) (lf 14832378005)) (node (lf 12349472928) (lf 1022425976460066828) (lf 12349472928) (lf 12349472928)) (node (lf 9003074083391570215076) (lf 122055723286548) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391803)) (node (node (lf 1384489) (lf 8412553066105004310580) (lf 1384489) (lf 1384489)) (node (lf 12249052440094292082700) (lf 1022418281220735008) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1958059) (lf 14899429402) (lf 1958059) (lf 1958059)) (lf 3482023))) (node (node (node (lf 1138699) (lf 117656804573238) (lf 1138699) (lf 1138699)) (node (lf 1369155862660448272) (lf 1116994970222968890) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1777753) (lf 124809469542470) (lf 1777753) (lf 1777753)) (node (lf 991351) (lf 120958090969136) (lf 991351) (lf 991351))) (node (node (lf 12147957909) (lf 1080983764853276679) (lf 12147957909) (lf 12147957909)) (node (lf 66524279136281) (lf 9298194958719975735382) (lf 66524279136281) (lf 66524279136281)) (node (lf 14967062742) (lf 8117261024846317568014) (lf 14967062742) (lf 14967062742)) (node (lf 3260685) (lf 999917878491414608) (lf 3260685) (lf 3260685))) (node (node (lf 4228079631) (lf 8043618180232095678508) (lf 4228079631) (lf 4228079631)) (node (lf 1630279) (lf 1022438071222370318) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 8117261029244364079126) (lf 66528037642343) (lf 66528037642343)) (lf 3359055)) (node (node (lf 12416524453) (lf 8486484157588052852788) (lf 12416524453) (lf 12416524453)) (node (lf 62128917192783) (lf 1022418281489170468) (lf 62128917192783) (lf 62128917192783)) (node (lf 892973) (lf 999906880153747488) (lf 892973) (lf 892973)) (lf 3391869))))) (node (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 8855446060660679245876) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 1022425978070679588) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906676909) (lf 8117504229121800667168) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403029131) (lf 123154362794038) (lf 10403029131) (lf 10403029131)) (node (lf 1450153) (lf 8855401027962940342330) (lf 1450153) (lf 1450153)) (node (lf 8120967257) (lf 1022438075651555408) (lf 8120967257) (lf 8120967257)) (node (lf 974935) (lf 12348522552) (lf 974935) (lf 974935))) (node (node (lf 83573018345606) (lf 1135026961187028997) (lf 83573018345606) (lf 83573018345606)) (node (lf 12416622761) (lf 8486511200076538052698) (lf 12416622761) (lf 12416622761)) (node (lf 53332287299617) (lf 999887087736193038) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277077) (lf 127557308317776) (lf 3277077) (lf 3277077))) (node (node (lf 6509830161) (lf 9150422824656682041388) (lf 6509830161) (lf 6509830161)) (node (lf 98530627489893313900199942) (lf 1022399588717477908) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738601) (lf 999887088273063958) (lf 66527500738601) (lf 66527500738601)) (lf 3391829))) (node (node (node (lf 1597587) (lf 837764092583575559) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 1008908577555300406) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698602707) (lf 16845684774) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510992464) (lf 8117396144929766834212) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5301723147) (lf 963872583899070522) (lf 5301723147) (lf 5301723147)) (node (lf 12550840499) (lf 9150611983537613340730) (lf 12550840499) (lf 12550840499)) (node (lf 9150593986187843141784) (lf 15235514460) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905775325369) (lf 122058541875260) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805780631) (lf 1080989263820882020) (lf 10805780631) (lf 10805780631)) (node (lf 1126004372998078634) (lf 9298185957018279116896) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8302034753247350751392) (lf 8117540248023215046670) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3260709)) (node (node (lf 8338730055520019054755) (lf 9298140892434703007788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973352521) (lf 1022405086409916438) (lf 5973352521) (lf 5973352521)) (node (lf 136905372803273) (lf 108861718052886) (lf 136905372803273) (lf 136905372803273)) (lf 3318163))) (node (node (node (lf 581639) (lf 1116987274648551468) (lf 581639) (lf 581639)) (node (lf 1062946280693907620) (lf 1135024762163740726) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1531274456747098132) (lf 1044959920468590648) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 811091) (lf 118758262374436) (lf 811091) (lf 811091))) (node (node (lf 11879456911) (lf 119855827861582) (lf 11879456911) (lf 11879456911)) (node (lf 11363464596172608782372) (lf 1135026961187029070) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 9224371956933029675210) (lf 90169349013516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1711436585126035516) (lf 107764890763326) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 14698111115) (lf 1135033558861054054) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 1022395190134030348) (lf 516151) (lf 516151)) (node (lf 13134568226422340206660) (lf 7010501419716539875348) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3473717)) (node (node (lf 8412526040113556504708) (lf 963869282075590708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 745547) (lf 1022408385213284378) (lf 745547) (lf 745547)) (node (lf 811051) (lf 96767358402586) (lf 811051) (lf 811051)) (lf 3178857))) (node (node (node (lf 1187973) (lf 1035926879402246196) (lf 1187973) (lf 1187973)) (node (lf 855780697633505422) (lf 1117019159478976566) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 135804250415303) (lf 12751495230) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859795) (lf 127554489745446) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 1135024762902249558) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 9150566962934502342742) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218715) (lf 120955675049996) (lf 139103322218715) (lf 139103322218715)) (node (lf 3449251) (lf 999920076709396548) (lf 3449251) (lf 3449251))) (node (node (lf 120957017735308) (lf 9297969755648862617644) (lf 120957017735308) (lf 120957017735308)) (node (lf 14161584323) (lf 15234859020) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 107762072190996) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178813)) (node (node (lf 3288670245) (lf 981883680853704756) (lf 3288670245) (lf 3288670245)) (node (lf 44535523139599) (lf 1022431475360464928) (lf 44535523139599) (lf 44535523139599)) (node (lf 9224444023323630321834) (lf 91270202834976) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3506547)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994520700901422022666) (lf 8855464075059188760628) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 131956429430984) (lf 16845668388) (lf 131956429430984) (lf 131956429430984)) (node (lf 7584211047) (lf 999920074293477408) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624270987) (lf 126452897726518) (lf 13624270987) (lf 13624270987)) (node (lf 132503030833321) (lf 8412697184591615311930) (lf 132503030833321) (lf 132503030833321)) (node (lf 103972048137830297584074776) (lf 13959454800) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986667575) (lf 107764488110136) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 1026943869269082208) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 8486529214475047567450) (lf 16711622809) (lf 16711622809)) (node (lf 1585320401323032608) (lf 96766553096206) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3211543) (lf 127557845188696) (lf 3211543) (lf 3211543))) (node (node (lf 1319057) (lf 1116987273641574444) (lf 1319057) (lf 1319057)) (node (lf 963880284776317062) (lf 1022418280415428628) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108807751488355205353373736) (lf 96767089967126) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3408215))) (node (node (node (lf 106501) (lf 981879285692973100) (lf 106501) (lf 106501)) (node (lf 33538393350157) (lf 1135009369000722486) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698569875) (lf 1022431476434206768) (lf 14698569875) (lf 14698569875)) (node (lf 132507057856721) (lf 882795691481989156) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1140973581) (lf 1008908577555300359) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 9298194943326812946490) (lf 12550824083) (lf 12550824083)) (node (lf 50033349713947) (lf 2056414) (lf 50033349713947) (lf 50033349713947)) (node (lf 1121531563521933528) (lf 1044942872669356092) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12416393365) (lf 1117018060839911524) (lf 12416393365) (lf 12416393365)) (node (lf 9224227823600260169882) (lf 9150666047623862812768) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1013430876934635680) (lf 120955809267726) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3260711)) (node (node (lf 88255274414891845003001860) (lf 9150593961442522431532) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399367) (lf 1022425977131155478) (lf 14027399367) (lf 14027399367)) (node (lf 8855486620552901755048) (lf 118757322850326) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473761))) (node (node (node (lf 1630343) (lf 837768495663366196) (lf 1630343) (lf 1630343)) (node (lf 1062946280693858444) (lf 1117012562409111606) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 124807723647036) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 8560081975002093977638) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 126452897726542) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 1135030259721961550) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956382669815962) (lf 101164465455116) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105000128748) (lf 118760007204926) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10805797013) (lf 1135039056419192944) (lf 10805797013) (lf 10805797013)) (node (lf 12819243169) (lf 1022407284762116108) (lf 12819243169) (lf 12819243169)) (node (lf 134705812644005) (lf 91269397528596) (lf 134705812644005) (lf 134705812644005)) (lf 3522871)) (node (node (lf 10846928731713944436742) (lf 1035926877187260468) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14698504331) (lf 1022438072027676698) (lf 14698504331) (lf 14698504331)) (node (lf 1941731) (lf 104463939911706) (lf 1941731) (lf 1941731)) (lf 3457387))) (node (node (node (lf 1253521) (lf 1116991672695062580) (lf 1253521) (lf 1253521)) (node (lf 1071961176731336846) (lf 1135043453861691446) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 135804653068439) (lf 1022431477776384068) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980582645) (lf 122057602334768) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161207443) (lf 1008926172358901850) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 9298167937122211463254) (lf 34638307581975) (lf 34638307581975)) (node (lf 138553499295962) (lf 5903633721598635327502) (lf 138553499295962) (lf 138553499295962)) (node (lf 3178761) (lf 114362497499206) (lf 3178761) (lf 3178761))) (node (node (lf 2214813711) (lf 981879282806997036) (lf 2214813711) (lf 2214813711)) (node (lf 1613893) (lf 1022401787338113038) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 118757188632596) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162439)) (node (node (lf 7046832169) (lf 1135006070466002996) (lf 7046832169) (lf 7046832169)) (node (lf 12322920481182758518798) (lf 138003608764448) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 925805) (lf 122056528592928) (lf 925805) (lf 925805)) (lf 3408249)))) (node (node (node (node (lf 1138823) (lf 8925921287) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 9150620987438333214772) (lf 1400995) (lf 1400995)) (node (lf 1080987069898621072) (lf 1022424878693253158) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7449927759) (lf 91270471270436) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155085) (lf 131950455947318) (lf 1155085) (lf 1155085)) (node (lf 16174686377) (lf 9298140900131284402234) (lf 16174686377) (lf 16174686377)) (node (lf 136903762043081) (lf 122060287008856) (lf 136903762043081) (lf 136903762043081)) (node (lf 2039929) (lf 999913478834225208) (lf 2039929) (lf 2039929))) (node (node (lf 5972893719) (lf 1080987064797626464) (lf 5972893719) (lf 5972893719)) (node (lf 33539064487963) (lf 8855473103149164445786) (lf 33539064487963) (lf 33539064487963)) (node (lf 123710025179345) (lf 999903580410855438) (lf 123710025179345) (lf 123710025179345)) (lf 3490079)) (node (node (lf 15100813457) (lf 8855401020266358947884) (lf 15100813457) (lf 15100813457)) (node (lf 1646665) (lf 1022431474555158548) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 10066821142) (lf 136905372803303) (lf 136905372803303)) (lf 3277145))) (node (node (node (lf 1155205) (lf 1035922479140667397) (lf 1155205) (lf 1155205)) (node (lf 90673421184014633310388236) (lf 131948912164918) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5973368853) (lf 1044959919931719728) (lf 5973368853) (lf 5973368853)) (node (lf 1085498367919587504) (lf 7231979450987862016036) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214731789) (lf 1035930177802911802) (lf 2214731789) (lf 2214731789)) (node (lf 31339638579221) (lf 1008923970718318670) (lf 31339638579221) (lf 31339638579221)) (node (lf 12765561280206010400794) (lf 6789068428839538032652) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1121531562716496056) (lf 13959299132) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14564139161) (lf 1135032459349426276) (lf 14564139161) (lf 14564139161)) (node (lf 68723570810925) (lf 9298194966416557129828) (lf 68723570810925) (lf 68723570810925)) (node (lf 811075) (lf 84672327663636) (lf 811075) (lf 811075)) (lf 3440941)) (node (node (lf 125905692565667) (lf 9298185928430976794668) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270277) (lf 1022438071759241238) (lf 14564270277) (lf 14564270277)) (node (lf 909421) (lf 127553416003606) (lf 909421) (lf 909421)) (lf 3391845))) (node (node (node (lf 598033) (lf 981883683739484212) (lf 598033) (lf 598033)) (node (lf 11879637135) (lf 1080987063388209206) (lf 11879637135) (lf 11879637135)) (node (lf 12618104419557713788950) (lf 127558583386172) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2007219) (lf 11140562982) (lf 2007219) (lf 2007219))) (node (node (lf 7674638256168252850316) (lf 138546787237893) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702591025301) (lf 1080990361923141710) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725987057755) (lf 104463000387596) (lf 68725987057755) (lf 68725987057755)) (node (lf 25636552814) (lf 127556100358206) (lf 25636552814) (lf 25636552814))) (node (node (lf 14832328853) (lf 1135043453861691399) (lf 14832328853) (lf 14832328853)) (node (lf 12752191648) (lf 124803965485068) (lf 12752191648) (lf 12752191648)) (node (lf 9003074085041039229092) (lf 8117396136133673811988) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3277113)) (node (node (lf 15503532199) (lf 7896044232040197341236) (lf 15503532199) (lf 15503532199)) (node (lf 6241787917) (lf 1022407286104293408) (lf 6241787917) (lf 6241787917)) (node (lf 1958115) (lf 118757591285786) (lf 1958115) (lf 1958115)) (lf 3408241))) (node (node (node (lf 1646745) (lf 102263641554998) (lf 1646745) (lf 1646745)) (node (lf 62125695672337) (lf 1026922976333381690) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076770979996205891734) (lf 1022431477910601798) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549813) (lf 108863462883376) (lf 16980549813) (lf 16980549813))) (node (node (lf 1220629) (lf 1035947770123173978) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 9298185951520720978006) (lf 1515577) (lf 1515577)) (node (lf 123160269373654) (lf 999881590177972238) (lf 123160269373654) (lf 123160269373654)) (node (lf 3293449) (lf 120959567364166) (lf 3293449) (lf 3293449))) (node (node (lf 4228128783) (lf 1116987273641377836) (lf 4228128783) (lf 4228128783)) (node (lf 1026930679425286276) (lf 1022425976594284558) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 14899380244) (lf 1908841) (lf 1908841)) (lf 3440973)) (node (node (lf 12416524455) (lf 9298122882434240004148) (lf 12416524455) (lf 12416524455)) (node (lf 7583965263) (lf 16845635616) (lf 7583965263) (lf 7583965263)) (node (lf 7315693613) (lf 104464342564896) (lf 7315693613) (lf 7315693613)) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 810742499986800684) (lf 1204363) (lf 1204363)) (node (lf 12550758539) (lf 9298276004821570879540) (lf 12550758539) (lf 12550758539)) (node (lf 745555) (lf 1022438072832983078) (lf 745555) (lf 745555)) (node (lf 1958119) (lf 96768029491236) (lf 1958119) (lf 1958119))) (node (node (lf 11611021453) (lf 138546787041287) (lf 11611021453) (lf 11611021453)) (node (lf 3959857203) (lf 9150593969139103825978) (lf 3959857203) (lf 3959857203)) (node (lf 1117015867454570696) (lf 15235481688) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1693419988264353848) (lf 120958627840056) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 3825475609) (lf 1135030260460388448) (lf 3825475609) (lf 3825475609)) (node (lf 11584825526706189451290) (lf 9298276025712291807322) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709890961569) (lf 107761669537806) (lf 123709890961569) (lf 123709890961569)) (lf 3391779)) (node (node (lf 87650737709102135901454371) (lf 8412697176895033917484) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 7047028807) (lf 1044959918052671508) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915945) (lf 7674728322658879438870) (lf 136904835915945) (lf 136904835915945)) (lf 3440987))) (node (node (node (lf 1105927) (lf 1080958477495304236) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 1008923970718318646) (lf 97318390243469) (lf 97318390243469)) (node (lf 6241853461) (lf 1022421581366280248) (lf 6241853461) (lf 6241853461)) (node (lf 1085497268139327664) (lf 107763145932836) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5436088337) (lf 1116994971095728186) (lf 5436088337) (lf 5436088337)) (node (lf 33538930286629) (lf 1008926169741606990) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610379350171) (lf 87970325725196) (lf 122610379350171) (lf 122610379350171)) (node (lf 2056379) (lf 14764703804) (lf 2056379) (lf 2056379))) (node (node (lf 6107389979) (lf 1080990363466727526) (lf 6107389979) (lf 6107389979)) (node (lf 1564735) (lf 9150666050922397696102) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 999887088138846228) (lf 1859779) (lf 1859779)) (lf 3260721)) (node (node (lf 125906229502117) (lf 9298239971626505338924) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638143177) (lf 10067140630) (lf 15638143177) (lf 15638143177)) (node (lf 909411) (lf 87971265249306) (lf 909411) (lf 909411)) (lf 3359079))) (node (node (node (lf 1187975) (lf 1026919677798285319) (lf 1187975) (lf 1187975)) (node (lf 16040468623) (lf 1080989262411497526) (lf 16040468623) (lf 16040468623)) (node (lf 119311441748119) (lf 1022424880303865918) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023603) (lf 999913477626265638) (lf 2023603) (lf 2023603))) (node (node (lf 5570207763) (lf 1026938369496236039) (lf 5570207763) (lf 5570207763)) (node (lf 9002839869819446395028) (lf 1135043453861691470) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 794717) (lf 107761535320076) (lf 794717) (lf 794717)) (node (lf 210014640652350) (lf 8117504248913009967172) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14832377997) (lf 8264952087519248678956) (lf 14832377997) (lf 14832377997)) (node (lf 1597507) (lf 1022431474018287628) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 9932603412) (lf 1892455) (lf 1892455)) (lf 3440955)) (node (node (lf 2751782949) (lf 8486340042399976734772) (lf 2751782949) (lf 2751782949)) (node (lf 12249124497688330010636) (lf 124805307662368) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 1859787) (lf 127553684439066) (lf 1859787) (lf 1859787)) (lf 3359091))) (node (node (node (lf 1006739467) (lf 119855693643830) (lf 1006739467) (lf 1006739467)) (node (lf 11216124826914660876304) (lf 1135009369000886330) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6510288983) (lf 1044959921408114758) (lf 6510288983) (lf 6510288983)) (node (lf 8121147495) (lf 14899609648) (lf 8121147495) (lf 8121147495))) (node (node (lf 810731505810817156) (lf 1080983766396960858) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279119897) (lf 9150666042126304673878) (lf 66524279119897) (lf 66524279119897)) (node (lf 1843297) (lf 999883789201260558) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 118761215164496) (lf 3162383) (lf 3162383))) (node (node (lf 4228046863) (lf 8264979109117012951084) (lf 4228046863) (lf 4228046863)) (node (lf 47834058006599) (lf 138003608616974) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755017) (lf 999883789738131478) (lf 66527500755017) (lf 66527500755017)) (lf 3408207)) (node (node (lf 15637749925) (lf 8855419039062914973748) (lf 15637749925) (lf 15637749925)) (node (lf 53331750412305) (lf 124805576097828) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175177957) (lf 107762877497376) (lf 16175177957) (lf 16175177957)) (lf 3416479))))) (node (node (node (node (node (lf 286731) (lf 3383707) (lf 286731) (lf 286731)) (node (lf 3959791659) (lf 9150593965840568942644) (lf 3959791659) (lf 3959791659)) (node (lf 101553901350691461298454544) (lf 1022431475628900388) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16980484269) (lf 114359947362336) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476770955) (lf 125353251864630) (lf 11476770955) (lf 11476770955)) (node (lf 1450129) (lf 9150548933142830039098) (lf 1450129) (lf 1450129)) (node (lf 6510288921) (lf 122059750137936) (lf 6510288921) (lf 6510288921)) (node (lf 974903) (lf 104465953177656) (lf 974903) (lf 974903))) (node (node (lf 963853893275631750) (lf 1135026961791287386) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416622745) (lf 8855446081551400173658) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401323098192) (lf 87970459942926) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3293461) (lf 999920078051573848) (lf 3293461) (lf 3293461))) (node (node (lf 1297089471455625232) (lf 9297996777246626889772) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 98531217821732469624815622) (lf 1022405086275698708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642281) (lf 87970996813846) (lf 66528037642281) (lf 66528037642281)) (lf 3424597))) (node (node (node (lf 1597603) (lf 837764097751072812) (lf 1597603) (lf 1597603)) (node (lf 33538124898317) (lf 1026922976333217846) (lf 33538124898317) (lf 33538124898317)) (node (lf 14430134467) (lf 124806381404208) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510992432) (lf 8560118002699601379364) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9961593089371192508422) (lf 981886982274367546) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12148170915) (lf 9298185936127558189114) (lf 12148170915) (lf 12148170915)) (node (lf 1117015867454455960) (lf 16846127196) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905641238745) (lf 12751192124) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12416393367) (lf 1080989262411497479) (lf 12416393367) (lf 12416393367)) (node (lf 1126004372998078618) (lf 8855473106447699329120) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1013431976714764448) (lf 999917874062229518) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3309861)) (node (node (lf 1351717) (lf 8412724198492798189612) (lf 1351717) (lf 1351717)) (node (lf 7047094345) (lf 1022407285433204758) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803241) (lf 8117504223624242528278) (lf 136905372803241) (lf 136905372803241)) (lf 3375457))) (node (node (node (lf 1171591) (lf 1135001673023848492) (lf 1171591) (lf 1171591)) (node (lf 8707655931444491223180) (lf 1008926169741606966) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1531272257321074708) (lf 15235219512) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 811059) (lf 14899511332) (lf 811059) (lf 811059))) (node (node (lf 14026940559) (lf 123154362794062) (lf 14026940559) (lf 14026940559)) (node (lf 11363464596172608782356) (lf 1026943867054456910) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 9224371956933029675162) (lf 999895883695128588) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1711436585126035516) (lf 999907981678657598) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 14698373275) (lf 1135033558995271782) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 1022399588180606988) (lf 1564859) (lf 1564859)) (node (lf 13134568226422340206628) (lf 7231862348601457147924) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3522869)) (node (node (lf 8412526040113757855876) (lf 981883680853508148) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 614411) (lf 1022421579353014298) (lf 614411) (lf 614411)) (node (lf 614443) (lf 101165404979226) (lf 614443) (lf 614443)) (lf 3309929))) (node (node (node (lf 1253509) (lf 1080962875541815348) (lf 1253509) (lf 1253509)) (node (lf 1071961176731369638) (lf 1135033558256894006) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 119311441649815) (lf 15235268670) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 8560118009296671146032) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 1008926169741606917) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930791) (lf 9298140915524447191126) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101305051) (lf 14899314700) (lf 15101305051) (lf 15101305051)) (node (lf 3482023) (lf 120959433146436) (lf 3482023) (lf 3482023))) (node (node (lf 120956615032972) (lf 837764092583657516) (lf 120956615032972) (lf 120956615032972)) (node (lf 13624729795) (lf 16845471756) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 108861583835156) (lf 128108608413863) (lf 128108608413863)) (lf 3244349)) (node (node (lf 3825541157) (lf 1008905279020580916) (lf 3825541157) (lf 3825541157)) (node (lf 44535523106831) (lf 1022435873407041568) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 96767761055776) (lf 1941613) (lf 1941613)) (lf 3539315)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 1417387) (lf 9150611980239078457396) (lf 1417387) (lf 1417387)) (node (lf 123159329702032) (lf 1022413883576811558) (lf 123159329702032) (lf 123159329702032)) (node (lf 925807) (lf 120957017227296) (lf 925807) (lf 925807))) (node (node (lf 11476885643) (lf 131948911968261) (lf 11476885643) (lf 11476885643)) (node (lf 11879686289) (lf 8486484160886587736122) (lf 11879686289) (lf 11879686289)) (node (lf 123709622509769) (lf 15235416144) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130791) (lf 7674737348549831868472) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677910037) (lf 1026943869403299936) (lf 1677910037) (lf 1677910037)) (node (lf 1116994424494424216) (lf 8855464095949909688410) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123710025212121) (lf 101164599672846) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277079) (lf 14899970140) (lf 3277079) (lf 3277079))) (node (node (lf 15100813457) (lf 1135001672419491884) (lf 15100813457) (lf 15100813457)) (node (lf 1035937878814244998) (lf 124804502355988) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789404901) (lf 101165136543766) (lf 132506789404901) (lf 132506789404901)) (lf 3424599))) (node (node (node (lf 172037) (lf 1008900883457245228) (lf 172037) (lf 172037)) (node (lf 33538124849165) (lf 119852807864374) (lf 33538124849165) (lf 33538124849165)) (node (lf 981902380672499858) (lf 1022435874480783408) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507057660081) (lf 122056797028388) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214731791) (lf 1008908580172857402) (lf 2214731791) (lf 2214731791)) (node (lf 837768498751226002) (lf 9150666026733141884986) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1558296054712647754) (lf 15571116136) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 1121531563521933496) (lf 13153894460) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14563877013) (lf 1117018059967332359) (lf 14563877013) (lf 14563877013)) (node (lf 33539064504365) (lf 9298240000213807661152) (lf 33539064504365) (lf 33539064504365)) (node (lf 1859683) (lf 14899331086) (lf 1859683) (lf 1859683)) (lf 3309863)) (node (node (lf 88255274414894044026257412) (lf 9298167914032467279916) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14564270279) (lf 1022431474689376278) (lf 14564270279) (lf 14564270279)) (node (lf 9150634525732254580904) (lf 999920073622388758) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490145))) (node (node (node (lf 598023) (lf 837768490630152199) (lf 598023) (lf 598023)) (node (lf 12819243179) (lf 1135026961187029046) (lf 12819243179) (lf 12819243179)) (node (lf 48934106488855) (lf 124808529051708) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056437) (lf 96768163708966) (lf 2056437) (lf 2056437))) (node (node (lf 11879587985) (lf 131950321729614) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 1080989262411497550) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810525) (lf 882782497342455820) (lf 1810525) (lf 1810525)) (node (lf 139105000128732) (lf 999920076306743358) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 10805797005) (lf 1135039056553410672) (lf 10805797005) (lf 10805797005)) (node (lf 12416589985) (lf 1022408384273760268) (lf 12416589985) (lf 12416589985)) (node (lf 128108474179749) (lf 96766955749396) (lf 128108474179749) (lf 128108474179749)) (lf 3178809)) (node (node (lf 10847144904496058220550) (lf 1080962874132054068) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 119860392116362) (lf 138003608715290) (lf 119860392116362) (lf 119860392116362)) (node (lf 2056429) (lf 108861986488346) (lf 2056429) (lf 2056429)) (lf 3506539))) (node (node (node (lf 1384593) (lf 1135006071070359604) (lf 1384593) (lf 1384593)) (node (lf 1071961176328683662) (lf 963872580610670650) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 9076798002144061571270) (lf 1044959921273897028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114405) (lf 11811651632) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013756563) (lf 1026940570734198874) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 8486529212276024311894) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123710025195735) (lf 7010438366023221690382) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211529) (lf 999917877820325958) (lf 3211529) (lf 3211529))) (node (node (lf 4228128795) (lf 1008900880973873196) (lf 4228128795) (lf 4228128795)) (node (lf 598085) (lf 1022405085873045518) (lf 598085) (lf 598085)) (node (lf 8781695141208057757862) (lf 999920073488171028) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3293511)) (node (node (lf 7046897705) (lf 8265105214304626065460) (lf 7046897705) (lf 7046897705)) (node (lf 12322920480632667160590) (lf 1044959918857977888) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584194605) (lf 10737909792) (lf 7584194605) (lf 7584194605)) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 126452897726469) (lf 1204359) (lf 1204359)) (node (lf 1532075) (lf 9298194940028278063156) (lf 1532075) (lf 1532075)) (node (lf 1080987069898621072) (lf 1022425978204897318) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 909391) (lf 6789194542823244169252) (lf 909391) (lf 909391))) (node (node (lf 9887652990688889487364) (lf 136348368306230) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174686353) (lf 8412724206189379584058) (lf 16174686353) (lf 16174686353)) (node (lf 136903762043033) (lf 124809469689944) (lf 136903762043033) (lf 136903762043033)) (node (lf 66527500640313) (lf 114361557975096) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214797333) (lf 1080987064931844192) (lf 2214797333) (lf 2214797333)) (node (lf 11584834534455804051498) (lf 9298194960918998990938) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123710025179297) (lf 104463134605326) (lf 123710025179297) (lf 123710025179297)) (lf 3178785)) (node (node (lf 1335331) (lf 9150548925446248644652) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 1022435872601735188) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404873) (lf 8117423158830949711894) (lf 132506789404873) (lf 132506789404873)) (lf 3342681))) (node (node (node (lf 1220741) (lf 1035922481221517356) (lf 1220741) (lf 1220741)) (node (lf 90673421238057828838834188) (lf 136347495546934) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6241804357) (lf 15235153968) (lf 6241804357) (lf 6241804357)) (node (lf 8892402629997261095088) (lf 999903581887250468) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3288473613) (lf 1035930177937129530) (lf 3288473613) (lf 3288473613)) (node (lf 33538661834789) (lf 1080981565829988430) (lf 33538661834789) (lf 33538661834789)) (node (lf 1558295504352788506) (lf 999880490532110348) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1121530463204868280) (lf 122060286918716) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1269787) (lf 1135032459483644004) (lf 1269787) (lf 1269787)) (node (lf 1423171021246464044) (lf 9150666049822886068324) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 811043) (lf 7231844334202947633172) (lf 811043) (lf 811043)) (lf 3457325)) (node (node (lf 125906229436579) (lf 8855473077860397006892) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012101) (lf 124809469149206) (lf 15638012101) (lf 15638012101)) (node (lf 893027) (lf 7010483408616565243930) (lf 893027) (lf 893027)) (lf 3424613))) (node (node (node (lf 598041) (lf 1008905281503756340) (lf 598041) (lf 598041)) (node (lf 16040468647) (lf 1117015860944044086) (lf 16040468647) (lf 16040468647)) (node (lf 12618104419007622332438) (lf 811068) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056439) (lf 7969849215037097885734) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 138546787237895) (lf 1204243) (lf 1204243)) (node (lf 828761849185206420) (lf 1117019159478976590) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 761947) (lf 7674728317161321299980) (lf 761947) (lf 761947)) (node (lf 210014640652350) (lf 7674737355146901635140) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14832328845) (lf 1135043454599921784) (lf 14832328845) (lf 14832328845)) (node (lf 12752126112) (lf 1022421578413490188) (lf 12752126112) (lf 12752126112)) (node (lf 8707908163813707907236) (lf 999900282278576148) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3309881)) (node (node (lf 15503515811) (lf 8043618184630142189620) (lf 15503515811) (lf 15503515811)) (node (lf 6241689613) (lf 1022408385615937568) (lf 6241689613) (lf 6241689613)) (node (lf 2056431) (lf 999920073890824218) (lf 2056431) (lf 2056431)) (lf 3441009))) (node (node (node (lf 1646761) (lf 8926117942) (lf 1646761) (lf 1646761)) (node (lf 1369121227708629008) (lf 1035930175722340410) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 9076798002144061472918) (lf 1022435875957178438) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443547829) (lf 114361021104176) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182836929063844724740) (lf 1080983764853276677) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279136309) (lf 8855473100950141190230) (lf 66524279136309) (lf 66524279136309)) (node (lf 15034212570) (lf 82472901722126) (lf 15034212570) (lf 15034212570)) (node (lf 3195149) (lf 14899789894) (lf 3195149) (lf 3195149))) (node (node (lf 1812127759) (lf 1135001672419295276) (lf 1812127759) (lf 1812127759)) (node (lf 125357547602052) (lf 1022431474152505358) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129454243941) (lf 127553281785876) (lf 62129454243941) (lf 62129454243941)) (lf 3457357)) (node (node (lf 15637749927) (lf 8265123228703135580212) (lf 15637749927) (lf 15637749927)) (node (lf 5436465169) (lf 1022408385884373028) (lf 5436465169) (lf 5436465169)) (node (lf 1024109) (lf 7969876233336327274528) (lf 1024109) (lf 1024109)) (lf 3219847)))) (node (node (node (node (lf 1335435) (lf 94566925910060) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 102259816349750) (lf 1417261) (lf 1417261)) (node (lf 680003) (lf 138003608813606) (lf 680003) (lf 680003)) (node (lf 1974385) (lf 7231952429390097743908) (lf 1974385) (lf 1974385))) (node (node (lf 774698310208405636) (lf 138547525812278) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959873587) (lf 9298167921729048674362) (lf 3959873587) (lf 3959873587)) (node (lf 1008925627905540248) (lf 16846094424) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543862660726840) (lf 14899675192) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5972959257) (lf 1035953265466703877) (lf 5972959257) (lf 5972959257)) (node (lf 11584834533905444192282) (lf 8486529217773582450784) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123709890896033) (lf 108861181181966) (lf 123709890896033) (lf 123709890896033)) (lf 3178789)) (node (node (lf 11208532131) (lf 8486484153190006341676) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 15234924564) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803301) (lf 8117450180428713984022) (lf 136905372803301) (lf 136905372803301)) (lf 3473755))) (node (node (node (lf 122887) (lf 1080958476085460999) (lf 122887) (lf 122887)) (node (lf 130304007577765) (lf 1035945568885194806) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973254165) (lf 882806688678707256) (lf 5973254165) (lf 5973254165)) (node (lf 974947) (lf 108862657576996) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 1135009369605242938) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286613) (lf 1026940568519524430) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733373595) (lf 6789140486433576091660) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 1818684) (lf 2072701) (lf 2072701))) (node (node (lf 12550627475) (lf 1117019159478976517) (lf 12550627475) (lf 12550627475)) (node (lf 4228341815) (lf 9298240003512342544486) (lf 4228341815) (lf 4228341815)) (node (lf 1859747) (lf 87970862596116) (lf 1859747) (lf 1859747)) (lf 3309873)) (node (node (lf 6641602578041397330052) (lf 9298276000423524368428) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8560262142083443769540) (lf 15234940950) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 909387) (lf 90170288537626) (lf 909387) (lf 909387)) (lf 3408231))) (node (node (node (lf 1253511) (lf 1026919680147488820) (lf 1253511) (lf 1253511)) (node (lf 12819193999) (lf 1117018059967332406) (lf 12819193999) (lf 12819193999)) (node (lf 122610110881991) (lf 936853182742134846) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056419) (lf 114360350015526) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 1026938371845161046) (lf 1812127763) (lf 1812127763)) (node (lf 1098977826827436180) (lf 8265123247394833252438) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8389402717) (lf 999913475881435148) (lf 8389402717) (lf 8389402717)) (node (lf 3162371) (lf 999913479639531588) (lf 3162371) (lf 3162371))) (node (node (lf 14832279693) (lf 8412526040109193527340) (lf 14832279693) (lf 14832279693)) (node (lf 4765294659) (lf 1022435872064864268) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 999903580813508628) (lf 57731273252903) (lf 57731273252903)) (lf 3473723)) (node (node (lf 3288670247) (lf 8855274923874838855732) (lf 3288670247) (lf 3288670247)) (node (lf 12249124504285802479628) (lf 1022421579755667488) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1859755) (lf 999889287967440928) (lf 1859755) (lf 1859755)) (lf 3391859))) (node (node (node (lf 1812045835) (lf 119855827861558) (lf 1812045835) (lf 1812045835)) (node (lf 1450157) (lf 8043744288718243676218) (lf 1450157) (lf 1450157)) (node (lf 8120901719) (lf 15235334214) (lf 8120901719) (lf 8120901719)) (node (lf 8121147479) (lf 127555160834096) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 1117012562409111557) (lf 1237015) (lf 1237015)) (node (lf 11511025036863824265240) (lf 9298239994716249522262) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332555800657) (lf 84671925010446) (lf 53332555800657) (lf 53332555800657)) (node (lf 3178773) (lf 999920077514702928) (lf 3178773) (lf 3178773))) (node (node (lf 1288063580436119574) (lf 8412553061706957799468) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 56630687899719) (lf 1044959917650018318) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642341) (lf 84672461881366) (lf 66528037642341) (lf 66528037642341)) (lf 3457359)) (node (node (lf 12416589993) (lf 9150566944242804670516) (lf 12416589993) (lf 12416589993)) (node (lf 7583965257) (lf 137999715631140) (lf 7583965257) (lf 7583965257)) (node (lf 16980517101) (lf 8117459193125526880288) (lf 16980517101) (lf 16980517101)) (lf 3441021))))) (node (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (node (lf 3959775267) (lf 9298167918430513791028) (lf 3959775267) (lf 3959775267)) (node (lf 132506252353737) (lf 1044959919126413348) (lf 132506252353737) (lf 132506252353737)) (node (lf 1135039063399366828) (lf 8117540257918819696672) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 13624254603) (lf 126450682740741) (lf 13624254603) (lf 13624254603)) (node (lf 1974449) (lf 9298122885732774887482) (lf 1974449) (lf 1974449)) (node (lf 8120901705) (lf 124809469624400) (lf 8120901705) (lf 8120901705)) (node (lf 7986798679) (lf 7969876246530466807864) (lf 7986798679) (lf 7986798679))) (node (node (lf 117657945956486) (lf 1135026961187028999) (lf 117657945956486) (lf 117657945956486)) (node (lf 16711622837) (lf 9150593986731289870426) (lf 16711622837) (lf 16711622837)) (node (lf 12986944727638820388896) (lf 90169483231246) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3326229) (lf 120960775323736) (lf 3326229) (lf 3326229))) (node (node (lf 1319065) (lf 1008900880974069804) (lf 1319065) (lf 1319065)) (node (lf 127008023060679) (lf 1022407285298987028) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807456308923179341512744) (lf 90170020102166) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473749))) (node (node (node (lf 7158066364012550996100) (lf 94567060324396) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 1080966172666970166) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430134419) (lf 138000520937520) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510795824) (lf 101166076067876) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 79174434898054) (lf 981886982408585274) (lf 79174434898054) (lf 79174434898054)) (node (lf 12148170899) (lf 8855473085556978401338) (lf 12148170899) (lf 12148170899)) (node (lf 1794139) (lf 1818723) (lf 1794139) (lf 1794139)) (node (lf 136905641107641) (lf 990899676335603772) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14563877015) (lf 1080989263955099748) (lf 14563877015) (lf 14563877015)) (node (lf 1126004372998013082) (lf 9150621011627589025888) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1013431976714698912) (lf 118756785979406) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3162407)) (node (node (lf 55528894341157) (lf 8486511174787770613804) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047159881) (lf 1022408384944848918) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052579048063176) (lf 999913476552523798) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408225))) (node (node (node (lf 1237127) (lf 1135001673158066220) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907596) (lf 1026940568519524406) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1531274456344330260) (lf 16845832248) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 679987) (lf 127554355527716) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 125353386082382) (lf 10805715085) (lf 10805715085)) (node (lf 11363446580124630417428) (lf 1080987063388209230) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9224371956933029609626) (lf 96766418878476) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1711436585126035516) (lf 999913479236878398) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 120409073868947) (lf 1117024657909678192) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819308721) (lf 1022401787203895308) (lf 12819308721) (lf 12819308721)) (node (lf 13134568224772871192612) (lf 999889287162134548) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3408183)) (node (node (lf 1368103) (lf 1008905279020384308) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 1022431474957811738) (lf 6107553867) (lf 6107553867)) (node (lf 13355938164704931299370) (lf 122056125939738) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3359083))) (node (node (node (lf 1384581) (lf 1116991672560844852) (lf 1384581) (lf 1384581)) (node (lf 1071953479747289230) (lf 1117024657037197366) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 135804250415255) (lf 16845881406) (lf 135804250415255) (lf 135804250415255)) (node (lf 1728691) (lf 101166881374256) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 1008926172224684122) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930775) (lf 8412724221582542372950) (lf 34638441930775) (lf 34638441930775)) (node (lf 16980353243) (lf 127552744914956) (lf 16980353243) (lf 16980353243)) (node (lf 3514795) (lf 14899773508) (lf 3514795) (lf 3514795))) (node (node (lf 120957017686156) (lf 94563234922540) (lf 120957017686156) (lf 120957017686156)) (node (lf 14161600707) (lf 1022398488803180558) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 999913476418306068) (lf 135805189808295) (lf 135805189808295)) (lf 3350935)) (node (node (lf 7046766629) (lf 1080962874132250676) (lf 7046766629) (lf 7046766629)) (node (lf 12322920481182758551622) (lf 1022438072430329888) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584194661) (lf 999900283083882528) (lf 7584194661) (lf 7584194661)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 11611234467) (lf 9298185932829023305780) (lf 11611234467) (lf 11611234467)) (node (lf 131955422724240) (lf 1022418281623388198) (lf 131955422724240) (lf 131955422724240)) (node (lf 7584211023) (lf 14899478560) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 131950321729590) (lf 13624369291) (lf 13624369291)) (node (lf 16174686381) (lf 8855419042361449857082) (lf 16174686381) (lf 16174686381)) (node (lf 136904298930391) (lf 16846028880) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130775) (lf 8117459206319666413624) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214797335) (lf 1035951066443415557) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 9150612001129799385178) (lf 1531963) (lf 1531963)) (node (lf 123710025212113) (lf 9529950222) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293463) (lf 127558113624156) (lf 3293463) (lf 3293463))) (node (node (lf 1843361) (lf 8265105209906579554348) (lf 1843361) (lf 1843361)) (node (lf 8486466154191170060422) (lf 1022421578950361108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835916005) (lf 990874387568099350) (lf 136904835916005) (lf 136904835916005)) (lf 3473751))) (node (node (node (lf 303109) (lf 1026915281966759980) (lf 303109) (lf 303109)) (node (lf 59927477723173) (lf 123151745400886) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241853523) (lf 1022438073504071728) (lf 6241853523) (lf 6241853523)) (node (lf 132506789224625) (lf 1044925280483246116) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288473615) (lf 1026922978548154426) (lf 3288473615) (lf 3288473615)) (node (lf 1482805) (lf 9298239979323086733370) (lf 1482805) (lf 1482805)) (node (lf 1558296054712647706) (lf 16846225512) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 1121531563521802424) (lf 13288128572) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12416458905) (lf 1117018060974129252) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860085) (lf 9298276029010826690656) (lf 68723570860085) (lf 68723570860085)) (node (lf 827491) (lf 127552879132686) (lf 827491) (lf 827491)) (lf 3244331)) (node (node (lf 88255274414894044227608580) (lf 8855464070661142249516) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15638012103) (lf 1022435872735952918) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579047833768) (lf 120956346138646) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3514795))) (node (node (node (lf 204817) (lf 98965106835508) (lf 204817) (lf 204817)) (node (lf 11879669903) (lf 1026943867054456886) (lf 11879669903) (lf 11879669903)) (node (lf 47834326425623) (lf 124809065988156) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007267) (lf 8560118003799113007142) (lf 2007267) (lf 2007267))) (node (node (lf 14027071633) (lf 131950455947342) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 1117018059967332430) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510321755) (lf 122055186415628) (lf 6510321755) (lf 6510321755)) (node (lf 139105000063196) (lf 120959030493246) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 14832378011) (lf 1135043453861691397) (lf 14832378011) (lf 14832378011)) (node (lf 104465954111648) (lf 1022413881831981068) (lf 104465954111648) (lf 104465954111648)) (node (lf 134705543946405) (lf 7231952420594004721684) (lf 134705543946405) (lf 134705543946405)) (lf 3211577)) (node (node (lf 88859811120682653817520134) (lf 1116991671687888948) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241787973) (lf 1044959918455324698) (lf 6241787973) (lf 6241787973)) (node (lf 1941707) (lf 999913476820959258) (lf 1941707) (lf 1941707)) (lf 3285391))) (node (node (node (lf 1646737) (lf 1135006071204577332) (lf 1646737) (lf 1646737)) (node (lf 1450033) (lf 981886979388588090) (lf 1450033) (lf 1450033)) (node (lf 8191327264458147414166) (lf 15235317828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114357) (lf 104465416306736) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161240211) (lf 1026940570868416602) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 8855464093750886432854) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123160269373654) (lf 7305586271203111387150) (lf 123160269373654) (lf 123160269373654)) (node (lf 3227913) (lf 118760544075846) (lf 3227913) (lf 3227913))) (node (node (lf 2214780943) (lf 1026915279751790636) (lf 2214780943) (lf 2214780943)) (node (lf 827461) (lf 1022408384407977998) (lf 827461) (lf 827461)) (node (lf 9076843046387410583718) (lf 120956211920916) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342663)) (node (node (lf 11342766245) (lf 8855401024664405458996) (lf 11342766245) (lf 11342766245)) (node (lf 1712209) (lf 10738229280) (lf 1712209) (lf 1712209)) (node (lf 8389501029) (lf 8117423164328507850784) (lf 8389501029) (lf 8389501029)) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 138547525812229) (lf 1335431) (lf 1335431)) (node (lf 1400971) (lf 9150666023434607001652) (lf 1400971) (lf 1400971)) (node (lf 1728595) (lf 1022431475763118118) (lf 1728595) (lf 1728595)) (node (lf 16175194343) (lf 999895885305741348) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940491) (lf 138546787041285) (lf 9731940491) (lf 9731940491)) (node (lf 1466419) (lf 8486511182484352008250) (lf 1466419) (lf 1466419)) (node (lf 136904298930377) (lf 1044959922616074328) (lf 136904298930377) (lf 136904298930377)) (node (lf 1693419988264484952) (lf 8117540271112959230008) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 3825410069) (lf 1135030259721961477) (lf 3825410069) (lf 3825410069)) (node (lf 11584834534455804051482) (lf 9150666044325327929434) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123710025113761) (lf 7674728318260832927758) (lf 123710025113761) (lf 123710025113761)) (lf 3211553)) (node (node (lf 2617548835) (lf 9298122878036193493036) (lf 2617548835) (lf 2617548835)) (node (lf 5436416071) (lf 1022438071625023508) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404841) (lf 999903580947726358) (lf 132506789404841) (lf 132506789404841)) (lf 3359067))) (node (node (node (lf 1351813) (lf 1035922481355735084) (lf 1351813) (lf 1351813)) (node (lf 97318390292645) (lf 138546787237942) (lf 97318390292645) (lf 97318390292645)) (node (lf 5570600981) (lf 16845766704) (lf 5570600981) (lf 5570600981)) (node (lf 1085498367919390896) (lf 104464611000356) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5435957261) (lf 1080966174076698682) (lf 5435957261) (lf 5435957261)) (node (lf 33538661834773) (lf 1117010363385823310) (lf 33538661834773) (lf 33538661834773)) (node (lf 122610379350227) (lf 81373255860236) (lf 122610379350227) (lf 122610379350227)) (node (lf 2072827) (lf 14496235580) (lf 2072827) (lf 2072827))) (node (node (lf 3959644179) (lf 1080990361923141637) (lf 3959644179) (lf 3959644179)) (node (lf 1423205656064114740) (lf 9298240002412830916708) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1876195) (lf 7969714097152671875092) (lf 1876195) (lf 1876195)) (lf 3211569)) (node (node (lf 99517413531813) (lf 9298194935630231552044) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564335817) (lf 138003608682518) (lf 14564335817) (lf 14564335817)) (node (lf 893003) (lf 8117288053041151606810) (lf 893003) (lf 893003)) (lf 3457381))) (node (node (node (lf 79791760605869320014184452) (lf 1008905281637974068) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12819243151) (lf 1135030259721961526) (lf 12819243151) (lf 12819243151)) (node (lf 122610110882003) (lf 1859644) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023651) (lf 104464745218086) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 138547525812302) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319140) (lf 1117024657037197390) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8389369947) (lf 999906878811570188) (lf 8389369947) (lf 8389369947)) (node (lf 25636552766) (lf 8117459212916736180292) (lf 25636552766) (lf 25636552766))) (node (node (lf 10805747853) (lf 810742494550982700) (lf 10805747853) (lf 10805747853)) (node (lf 104465954111648) (lf 1130511268005314572) (lf 104465954111648) (lf 104465954111648)) (node (lf 9003056068993060733092) (lf 101165002326036) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359035)) (node (node (lf 1035920284480454790) (lf 8264979113515059462196) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124504285802479684) (lf 1022413883174158368) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1958091) (lf 120956614574106) (lf 1958091) (lf 1958091)) (lf 3457393))) (node (node (node (lf 7379454317793767374980) (lf 9060335670) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1369155862660481040) (lf 1080966172667134010) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 9076798001593970114710) (lf 1022438074980466758) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 118759067680816) (lf 2023543) (lf 2023543))) (node (node (lf 12147925139) (lf 1080983766262743130) (lf 12147925139) (lf 12147925139)) (node (lf 66524279136297) (lf 9150621006130030886998) (lf 66524279136297) (lf 66524279136297)) (node (lf 15034212566) (lf 7010456380421731205134) (lf 15034212566) (lf 15034212566)) (node (lf 3244301) (lf 127556637229126) (lf 3244301) (lf 3244301))) (node (node (lf 4228079639) (lf 837764093925867564) (lf 4228079639) (lf 4228079639)) (node (lf 125357748953220) (lf 1022435872199081998) (lf 125357748953220) (lf 125357748953220)) (node (lf 66527500755045) (lf 7010456384819777716246) (lf 66527500755045) (lf 66527500755045)) (lf 3490125)) (node (node (lf 11879653541) (lf 8412697181293080428596) (lf 11879653541) (lf 11879653541)) (node (lf 53331750412361) (lf 1022413883442593828) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389500973) (lf 8117450185926272122912) (lf 8389500973) (lf 8389500973)) (lf 3375485)))) (node (node (node (node (lf 1597579) (lf 94567060127788) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 963872580610506806) (lf 26941055131685) (lf 26941055131685)) (node (lf 679955) (lf 1044959919260631078) (lf 679955) (lf 679955)) (node (lf 62129856913489) (lf 7674674287159932289060) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1171471) (lf 102263507501114) (lf 1171471) (lf 1171471)) (node (lf 3959840803) (lf 8486529196882861523002) (lf 3959840803) (lf 3959840803)) (node (lf 1117015867454570648) (lf 124809469722716) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1693419987324829752) (lf 127555697705016) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 5973155865) (lf 1035953267547095140) (lf 5973155865) (lf 5973155865)) (node (lf 105015911276699) (lf 8855464099248444571744) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622460577) (lf 8117504219226196017166) (lf 123709622460577) (lf 123709622460577)) (lf 3195173)) (node (node (lf 12013838499) (lf 8855419034664868462636) (lf 12013838499) (lf 12013838499)) (node (lf 5973286981) (lf 16845537300) (lf 5973286981) (lf 5973286981)) (node (lf 136904835899593) (lf 107762206408726) (lf 136904835899593) (lf 136904835899593)) (lf 3490139))) (node (node (node (lf 188423) (lf 1080958477629521964) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 1080981565829988406) (lf 130304007577741) (lf 130304007577741)) (node (lf 6241689621) (lf 1022435875017654328) (lf 6241689621) (lf 6241689621)) (node (lf 974931) (lf 999913477492047908) (lf 974931) (lf 974931))) (node (node (lf 9731956877) (lf 1135009369739460666) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 1080983764853276750) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610245066907) (lf 7674584201973245181964) (lf 122610245066907) (lf 122610245066907)) (node (lf 208915598770268) (lf 15570108476) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 14698111123) (lf 1117019160485757030) (lf 14698111123) (lf 14698111123)) (node (lf 4228341815) (lf 9298276032309361573990) (lf 4228341815) (lf 4228341815)) (node (lf 1876069) (lf 6789140490831622602772) (lf 1876069) (lf 1876069)) (lf 3375413)) (node (node (lf 8412490009117514285188) (lf 837768490630168628) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 16845553686) (lf 1663051) (lf 1663051)) (node (lf 909355) (lf 91269800181786) (lf 909355) (lf 909355)) (lf 3424615))) (node (node (node (lf 1384583) (lf 1035926877187244037) (lf 1384583) (lf 1384583)) (node (lf 12819161231) (lf 1135032458745249846) (lf 12819161231) (lf 12819161231)) (node (lf 135804653084887) (lf 972881979761164350) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056403) (lf 118758396592166) (lf 2056403) (lf 2056403))) (node (node (lf 10134659219) (lf 1035945571099918422) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296204436) (lf 8412697199984778100822) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8389402717) (lf 114358605185036) (lf 8389402717) (lf 8389402717)) (node (lf 3293443) (lf 114362363281476) (lf 3293443) (lf 3293443))) (node (node (lf 87971266199692) (lf 8855247897879028072492) (lf 87971266199692) (lf 87971266199692)) (node (lf 13356277955) (lf 1022438071088152588) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 104463537258516) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506491)) (node (node (lf 3825541159) (lf 9150422829054728552500) (lf 3825541159) (lf 3825541159)) (node (lf 12249124504285399777292) (lf 1022424878290599968) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 2056363) (lf 90170691190816) (lf 2056363) (lf 2056363)) (lf 3424627))) (node (node (node (lf 2885787659) (lf 123151745204229) (lf 2885787659) (lf 2885787659)) (node (lf 11879686289) (lf 8265105217603160948794) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769431) (lf 16845946950) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 882806686598266936) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838921751) (lf 1117012563281772634) (lf 5838921751) (lf 5838921751)) (node (lf 11511308765289750265880) (lf 9298276023513268551766) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332555800609) (lf 7010483402019495477262) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195157) (lf 120960238452816) (lf 3195157) (lf 3195157))) (node (node (lf 1318945) (lf 8486340038001930223660) (lf 1318945) (lf 1318945)) (node (lf 47834057990211) (lf 15234875406) (lf 47834057990211) (lf 47834057990211)) (node (lf 62129454227497) (lf 7010483406417541988374) (lf 62129454227497) (lf 62129454227497)) (lf 3490127)) (node (node (lf 15637815465) (lf 9298140896832749518900) (lf 15637815465) (lf 15637815465)) (node (lf 7584096337) (lf 1022424878559035428) (lf 7584096337) (lf 7584096337)) (node (lf 16175177901) (lf 108862389141536) (lf 16175177901) (lf 16175177901)) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p30857 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27a430686e512c20fcc2f583c11e3227f47c986e90fa21fdc313826f1f7a3f4c50d4fbd8c0a090a7c9c8031fd21b6409a833b1e613c662f586e512c2183435d8261038e3ef47f68f930c0a286c7ef88030dd21fdc78c86be9fdb17ac4f483f30dca258430685cf1fbe200c37487d10c4e09bc12146e58dca27a210fc8070dc21f242f685c710061ba43e887b10c4a087c2a24fbd8c1a14b429b8539141a284c34085751f793fae7df88089fd31e5c40184b51fcf18fc3694fe58a7614f401346e584c21b927f1c6830da53f863ff87758fb21dd2372c3f30bda183437286270fa21ba44018fdf9f9a1b4a372c3c107e61834137834504d2027c1f489cf0efa1a14372880b0da53f763128fdb8ff21fec3e94fd99e461f4278cc4cd1e313f5e20d84d509593f5640186e90fee3f4e26c86be9f93183436a4fc58a6e180c7c9426184c20d0c4e746e3867e273a130c6e3143617d41304f379f6e200a130c5c91e6e07bc3718a1b1f9a07c430485d90bae175436a88030dd21fdc36086bf099a090c4b0833113be098433384d713fa051426442618b9217542ec8f3703de1b8c50d86091f9a1b5440186e90fee1b040f8824312c20cc44ef826106451efe1e389e88dc73f344e783431e6e07bc0fa8fc5141a14bc30481c70db6202437187bf03a618645098a171fa615827dfc7ef0f7d3cde30481c71f92067479b89fd03aa186450989e9142e14c434083c71f7e286c7de8fd38ae615d47e28a0c9fa317642e482429f7f284c7df8fcf8dc21e64794478f8f821f643c74fcd8d0a273a7e5c5c70f3a1f643e54f379e6e186c5094fc7824e040a79bcf370d12273a7decfbd0ac13cde30c8a171e6e286c2988609038e3f1c7de85629f8f3f1c4f8838113d13cde2988fc9033a18240e38f370ac215cc7e28a0d0aea3f2a7e2c5d30b923f1279bc7bb0dd23cdc7e5c619142d3cde30e855b0ba617247e68fcb141a154c79b85589f971ec42988fca9f9b1ec42988671141a3f2e2ba85e706de150a7e4c86b1f693f1e21186810c12175c2ea85e90da6200c37487f70d7e133426184ed09ba28127dfc6810c123efa7e2c6710aa53f0e25683dd1f831e5c40287709f7f201c3694fbd8f7e1b8c7ddc8090da53ee63cb8fb7900a1fda7dac61b03ad3ece06f80fa9f63186c7be4faf85fe015c7d6c7530de31f3c3784fab86be0e3216fc03703de06740e042d585aa194c16f4fa988461312071c0e501c619a27d3c2a306453e961d5840e9f47196c333846c9f43115c22f86689f3f00d409580769f1715941d78f8a9f3b06740df81bd0cea0b627cdc19d037d3e560258f948eb30cc43ac4f999f26178c35c81489f2f07c40f782429f2b0d941c54f938d7608442f14f87841a3e1a7c5c0491f153e4602481f300ed3e3e0f482fc8003001400081e503513e363fa87369f17075c012838e9f130eac2094f878c36099a7c2c04b075e01da7c1ce110c4238127c0c3471bc93dfe0ab82dc8e3f1fd438f4011809200427bec1ef009206740eb401183ae004403b476b8fe61daa7bdc7570ebe1ba437387f70f3e12c42db86c49ef30844124815506513dde35b86010ce21b2a7bac6b709d219ac3664f7386120c2c03b4f718d0a0d0c36d4f6f877201da2dac5b50d8a1fdc37487570fb60c542e186488b6b16d42dc8649062a3db63ef87ef0eb53dae035849c9ed31ddc2e386e70f993d9e21186b909960f241c64f65900a1d5a7b1c29d0d0a0c747b0cf470da93d7e7a985049ebb20143d244118dc2201a205c40b00de10427adc3f107820f72789cf1309953cc635d8f309ea318141234f438a5e17cc7a14f1f8ba20c8a59dc5370aa12c4e19283270ca617443684ad38c2a0f1c369863f095926d618382d892732b4c59d84fb1e3e2cf44da8b130f3e1b9c49c4b1395a62cec7ad8b131e3e2cf433586b70d9a106c7a84f5b9e3e2cf47acc66b0d6e3d6249cc66b0d6e24e47acc4e70d9924e63dc866b0d6e24e43658ebd18aa179430084f316621a3c1b78ead0a860ddc2b98f5787661aaa4dacf1f167a19ac35b8f4d099a139c589841b07863d443cb86e90ee21ec436585e50c02181459889b50a5e0dbc1ef822d0a8d3d5609d831c9ea73c8c3d24f51899a139c5898f4f878612b27a6c66b1e431adc3664f1f9e423cf43fb86e910063c7a79ec4df1e713cbe2fb83330d811d6679786e90fee3cf43ac86e11e97201c36c85b30d813d1e4038f458ff61d62797c75710060c5c32086d69e3f3c7c36c4ad395a63c861a18a6095a72b4c5538f21167a1adc7a38a11054619cc7a585d106460ca47978f449e973c8459e8f498d6e1b2a7a3c6790dae200c37487e909061a6c17a8a609e8b05145894f43834e151a569c67906821b5c40186e90f4a120c5698f4189b63cfe1f885049e43137c7904f3d863216e43604f218cf23ce43fb86e910063c8279dc6bb06453ce62fa86be9e6f0ed42d74f358f2e1e6437486e10fee201c799c6bf0b661b4a798c211064d3cbe33c833b0dae201c370879909a20f0c258813b068a2a9a796c5c7100e1fec3e44f2b8552075a794c41b09ae12b2793c35f075219b41b94f2582760c62791c80510053c863698f1f8c2a2b4a78ec6850f3e1b5c78dc6e710193c660a28f178992199c1944f1589923c4e214842b004d16a61e0838107cd169e2d380750b51) (ReplayFast.packedGroup 6 0x1a04308847306f21b6c7f5855e8f1f1a1c228878f0abd3fd63fa86f49c5304c4657c0cd00ed21764188c270cba19542ea864d0c6618c4356904503fa034442e8caf00ee3e44025856b1fea251242ec85d195f00dc01c8caf1816150463848b586620cbc40c485d81a2193432a86ad03fa411432e85d50d7601dc7c88017009615ac183828f068e21747fa88b510c6222c41b81a7065e0cfc7144ff5995e308c2ae8c7e9063309c32e86550baa193482388310b3a18cc31885510d5a154c0fe80d1007201dc00b885d83fa0c1c14781bc9063309c2ea883110ba07f42d28632984f19542ea864d0b4618c44ecc3b70d552176418904713b240f435d8c59052a21724ecc831208e177c2ea86bb0c6e18cc2c98c2718b221740658247060e3fd482189d89feb0cbc824485d860e21747b988af065e216242ec8b1065e2172613c3ef0d72177c35d8b11154a24cc49a8b3300ee0c1c30880cb0812283c1238b2315a226cc0e283c709a217e4102832d17fa3fd41148c269063411c32a864d0d5a16942d18830a07b24cc49a90149063311c62c903d10620cb419782bd1366412c5cf503d8baa1aec45888af207a413403b48318cc2177c2ea864d20920b6401a8831126a01dc80a904d8c6e033c1ac4831866200d4825883100ee40540c58358a097177c147835902ae091a824c85d141e21641988077202a257404d8246a08f198432a86bb0c9a41142ce8c5906161abc6238131025a0b645cf82bd141e27641ac8331051e2572822c6550c9a1aac09986aca0870ccc4be50418702231a81fc36b088132ae2778caa91db23bc4768076a07b22c44579014a0771c7c37647818dde1f9c3c05035852201da390c7e70e41409e0998076a02b0a541498076863308141988318a01318641344fd58222047c2294fcda0123ca27aec42306ce0e2a3e4c29d02763d5425787618ec21da43d047c7867e402a3cbcf5d0f2d0ca6345832886230c440a389de8f1b1fbc3c64311a06a0c4450d860512c208143008a0d0a5e17f450b85e513d2183c1f985c70f8e20143d887710fa2189c1b7854704520f6a208c4110f911de630783f30b8e409c1f346e381a201da227c7690ec10c46371903b12c2180c506852f0bfe285c2f285d10b9218347e686d31006202c4048fd5100a1f643f789fd0fa21fdc3be87cb0e921f7c360901509be28144f4834109da0f041f989f10b8e189c1f483e7062209bc04f864904ce113c0e387788dc740ec4b084e1202a1fdc40288030dc6190481e46e38bfe285c30686e30da940f61a08fcd207625842ff8a170c1a1b5481d89610c0628342978803101220143f787f70fbe4054324841720791f063ec87c0a07b173c2e684cd09b2130c4fe503b8bca0cc437483310eae08144e79039853a40de19e8314a06b0f044f450338a5e1ec43b88547045a0f82818c8030eae1b54817c641062940b61a08314a0573d943fb50158bca1afa807c42109593fde09d84b09fbf08ac3134fbd870231f278ec7fb0f4d1efe0a28fe68ef30bc44e746e1900a1de20a3c9e90c2a051c3cc86e1100e3f7a368c6810c221b4a361c5db0cc61322194c0ff05e10c9e1c0855e828f3f9c09a8147143605144fe87bf09b212c20a3c2150d76051c36183270652194c36884e713fa0f0c8078fd68d871aec10a8fbd028a27f40a386bb0ca61b444e784cd06863c743614147842a17242e585cf0bfa18143008a1712c2283478b89fd0786051c7f3421f8186029a0a3c1350a5e051c30689cf1ee2201c10f86e10ae615d43cc90149e2f1aec0a284e71e2d1b2e2fe86ca9e3f0ed403b47c98f321f247fb46c388361b0a78ac6bb1e2a0ca478b82a905563fb2366c6bb0d9a1b3c3298f1e8de31bc402b4f158d76178410c821b1e2940a638c87518fce1d42813c7c90ff61dea3aac7a30ea940962108452a047183436950218c3218da80fc7cb0b8d407627186cd0ca2130a80dc3811de93f4e35d866705520aac7e984caa0331b843fc501787e6189a809c5f51fa91ba637487f70d813f9e35d8215068a0c9a3d6c7ad20263f9a800d0010f19405625a8a13084215ac34889f0a0271e5c37487f70d7d404640287969fcf12c425785bd1fcd403e3cc86e1100e0cec80589cea01b185436c4b138d762c4a805c6850dad1eb640188070dd21b843fb879920151b9e37387ac9f5b015c7d68300a01712c4804c5b70d7d401e0738108a00b3fa44f450038d760c9a361c7bf0959127e2fb86c30da5126e24d8073093d11d62fa8ffe88df11d432c846ea0031fbc4044fff8d7e3ff679b8ffb8d02184436a45638a62158a7fcc5f50d8d1b0e79b86c29fef12b432185c69feb0f747e187710c863fce37487c70b8d1e7e3cf8f1b1ee13fc6373879e9fdf1aec1944fe98bea1b9626c84bd8d7e1fdc374879710062b4a130c7fb0f31051e25e8a1b0bd2098437282df033a219c0f781bd1f8a0844306886b028e0aac4e786851fd227f47f6c3cb1fa53fa62f4860d1faa1b4a0a3c6bb10d6219c1948fdf028e3f544fe4147811e051c7e9c3c9004d12f64f485eb09793ef61a28322897b219c372819d03de0b7c0de821104c23f1433886030d761b4426683bf0c1a273c34284bd064e0cec12886d5048e200c04986e90ee23e4e1f983dc897b13341df8135097a27f425886d31e3310443cc46e5842a)) (q (ReplayFast.packedGroup 6 0x1cc601b87308aa317ec2a84c278bfe309a361c6b90d853c9e01c8f269e4b0cc409d8f7b1e49330e115822719850fb61e083ec8dbb1b74005504f872e10126dfcdbf1bc605ac68450498cd203c47955047884a109c0134ffd9bda3acc2818eb69e5717742ed80911fc93c6e0b38161010602723bfc6110ac11b6e30a83e90db63c6c3bf4f1d818a022a762c20d018a032c1338f7d048936de1b2838c97d7193c32b86aa8117022c0534bbf8cda167435548c18be6069c118436786ce22ce025846e906b0f041f883e890071a043418af88f771a3c23886510d5d1ad6108814d048d0d9e347846f08e20d9c1c646b38d66192c35a47b78a561d5e24b88c08e87377469d82bf1bcd1cc602f8017038112a66898ec707ca3b12191cdb71b0205d468040598822019c01b8059006a2fac2ef8593064612a45df9046895300d401b8bbf0822019c02c85df0b260c8c5f580390aa220d42fb84a9115e221448f8205067e3ff2254c06300ce01942ef859300d2004402c82870c320c8c2b9904904ca080c2f087430952212419f8f1c895314bc2fb81a705363cac2a28731067e1ed440288890fde1d5c3ed86810ffa0c6c32486c5026a12a420b84cd099221ea3a1c52f0bee186442588b310e2069c34086110532151439887b7100a1f643dd88030e86158416182e50db541262fb85df0b2615cc30c833b209214bc2fb884b116621c40d386110a8a1ec440288031ee1413679187b09e3b17dc78e9049840a3cac4308ffd8c2232ba795c205034e0a6c42e87309e3b00dc78e884a906b104403380590bbe164c1918c2717d600e42a88835105e17bc41086c106823ff2191c2870c3208541a282651e560c8a78ec1a71c6d1fe678e87f8a08f00cc01b8c01116a212c1998820a077045c7d7445b8ca2116c357473f8bde14bc3d8873f0fee151c164843f0d8940c62f786c09f1b14e47c647318a5e1ec43988545046215cc13786328e6b1f6439a502d9c62356c15f8e829f6f0f1c7944f8d8b261a344184f6d8b26185c3194caf8d823edc818477d8fb21df2655c0350066003c006816702be329625d81488dd31ba43ab4c7188b219a25f5c5df0b26250c2b980390aa224cc01a80370c32309c4228287194a2fac30886810be614bc2a287b1100a1d5c3dd8c710ac2071c1328203042a22f414d832d2059329601a8037034e2faa63fc2ad0cd131c61a28899117a08141969038988300d401b8bbe98631edc3ec8742984f00cc01b8c018502083412247338f6a1fbc3994beb90da2efe18382d48fbf1fbc20b87de976f3db43244b918a8232b25b2c1db183d28561b78e3a90bb20143ab83149063185c2b547cb9f820f5a330c68f091e1aaa2efc619050e18ca2a8c5370cda16742a84411882200cc01b885d1062177c50a862f048a164c29786b90d7617c43308905117a250c42283c3040a18442e387cb0fb21e747eb46618ae619825abc7d90f6d2856208803300722852330c5ef006a00cc01b80390a5e1984326836f09c2150c5ab8b9118021ed43f787fd0d8a08b416082dd103128566478c7107a22d923c0c6110abd1bbe3f386ef00ad1016202878100ad1fd602b903b0351197e3da87ef0ff919560928076882320c442e84110fea197c2ea8637184e1ae432a864d052a40547b986af092a126465547098fe61c22460c49900ed21f60978cae8cbf17bc2c985730a5e0114025887d0d522854460865e8fbb1fec3ee86489183323c63f83e51701197e32f80470096195423988c1193a113463f4a15808e2efa43ec0470d72195432686af10fa2efc50a82e9188d28560248c2290fb11e443e888b10ee184450a848f10f210841c0878e942b220c26984bc8feb20c442e8c2717d619543268a150d5e18bc5db8f728dff1fd437f4beb984e20c4065840917d51bd637a8f8d04f53076197897a97d714fc5f58b6497fb1c640c24beb8d720ddc2758c7107aa329250ac53f0d722854065840906ee13ac6528c7107aa2d9250ac62f0b4a177c2ea8a151816410a50aca15176f175402285df17f9285635c8077092a32aa208c85d0b26169461385d5050e18dc2088a1496f7135426d8b08942b195432686af0baa177c35c8c0b2086285435d8bb704ce075c00e802102923f1c5bd4bb78caa193435790430d72187434980c504be01dc08584950262049c2798c4118622edc5f58c1d03d202e41748bcd84f20bfc3a8873896f71ae427a8b7b176e05d45e65043893240f62048076981701145fec04904cd285632a864d0d5e319c19d8a1517fa01dc098835697fb0cec0678356882317541438637184e104450a833b0bbe175413480c51ee5285635d88bf067e2272208c85d0d52175414386370b2616942b988310a7e309c2ef83070616104450a8f73002e07041214a158baa18dc2ef80cb048d104629f81c508221aec45f884717fa21ba208c53f038a14bc32f865500ee10248218391082203f48238c0b207a2852823d03d136d302e5fe8c0aa087410c07e841185e61aec82485f318162ff450a868108212ff619681a717f9302e35d89e1034e302a208d04b040a411c35c8a4d14ae184436d84d107861042825c29b053a2742824c985136e25d4342829d208f184436d82ef10121d263f78748a0871ae432f8655208541163f787df8fbe1922821c47319551bee3f986faa07b) (ReplayFast.packedGroup 6 0x15a2bdc6010af616ac355457b8cd611e4354841b0af509e602b872f04f13c962bb8dcd8be23e022bdc57b04ff135482887fa82173734085827f00e2406c1f6849114ce16bc7928f109b9b042c13f806b00e229845198fbf14ce16bc84a8a3f07220e047488ef70d2a3bbc09881271bfe368c0b781691b994256530908589da4212849cfb90d8942462fb86c49f7f2984085827f093201c435985ab0cda1abc308865b0ae60fb451f86870a6228cc1938fbf10121b54847c33b0682289c845c2151e75042e085827f00d628fc5298a6114660e44209838107e23baa7e6c26120323f322bdc36b06de296c3008b3a8217294c13f810b00e22984446889108960fb453385af21163a747888f2503da15ec098812d024e383c6b98db10306035c846c1010e121b7a845ca6104fe0fb45338a5320f313d43688807203220243d1867b09061a5c2bb8a5b1f3b3cf483c47bb8ce22cea1f6c68f00e212543598f9d0d5d09fe1f6901b04fe0fb43dd8a610da2201c130901920ce201453490898f7a41962708f0c8f7b133479c47bb87da09fc3de87ba87db09fc5308531210e13b40838a3f14660e4430886d10702202c6d18e910efa1f04193906514ce1a5477785151bfe05bc1f65065883241922afc55f100b19c430088050d91157e5338a6114b6169c2bb855ea10f2984842ca490da2420e40382610ff54206044821e9b9b34746e6907f8112029a7b1c0cf081d1eee3dd8a488faf223c449907d0676063c1ab47bb8d1e123c3dd84270206039c3eb47bd84fe2984298868f091e1acc21386af0d02106c2b983790cde19ac3368781139a29a452d87bd09ae17bc3b490191ec61f72832c68710164194404507d850a0a0c03b50658f821e343c084510ae611e43594f638a8a0ad4362427f9ec641947b1827f14a5403e26883c3201d09fe5308a33203609fc368501b9466298451f8391203509fe403880d20321b9c13f507b89a23d3a83cca6920ef19c483ac60120dd41ce14d831c8f2f1e5c284507188821e243dc506f89ce1b227b1ca5314c228cc27b86810da22024403880d0f464064373827f20de29a45338a5314c2129424186970ae615dc52d86710c022cec2a98fab1efa3d8a837ca530da241b6403906ba0323cf213fc68f04fe29a433586af08f23d02834c4db0a0909fe449888f09ba1afc2f785f714b625c433686af0d5a11e42d0850900ee05fc13f83588b530fc42d4506794ce298452d85a70aee3c42832ca5314ce12942418f08a0c711fc78450618dce141282fcdd902d236c282ecd0502e233d282dc1f70389416633586aca0af07fc2d550558836414e1e384ac851b0a341448076a0a311043c2879aa09f008c081504381ce040a819c4830d2d407e1e184b0a03b015c397827a884f11bc236842702053f5e276842309853ebe3358f489f3b19b42d54f8186de150a2afc6870abe1a5c2268db29ef307fc2d74f6789ae3f327b1ce5f0aba3bba792ce9d0d2a3c22789c35f071d3b167f884ac9803046c7d7487d88fa1a5a402c4e314921fee1e18fd68fe7010c82747ef8be640ca3bcc3c10ef11fb635d8f788fcf081479247e584fe3b123c7c5310f1d1f8e20390428f930cf43e447e18d723c4a3edc0371f390c9e34383268fb31ae480e47d780963d9a3e7c33f1ec516a630985a88eff14c43bf445b8cb2116a3c0c5310f011f362ff8c008f6707f443e47af86923e022a1c52f0a8503d601680f48abf14c42af41ad805e06b20d5c02f035506a601781a8812b00ac04a4101807e0402052c03d0149073602081cc839f01040e741cb8082072a0d7c02f035d074602081d0870b010c1c2438380860e0a2b0c5310ac1066e3fd819a8f071fec3c147698ff61eca376c8050dd91cae3e7872a8e471f3c39146f98f9e1be239dc7cf0e751ca63f387288e031f9c380474b8ed21d2a3a2c7690e891e263d787888eef1ebc3bb47138f5e1c4a3e2c7d9203d1ed63ec87d68f471fbc3f647418fde1d023c2c7ef0f091e563f787b48ecf1d9c3ca476f8ece1dba39ec7a30f891cbe3d1873c8e5b1e8c39647258f461c9236ec7f30db91c9e3f987268c931f94324471b8fc61922379c7e10c911bb63ed86488b8f1f342e3420b8e5e082a0cdc71b0335015e37980568dd71bb402b46df8dd6015a005c6df0015401e1b785f107be024c12481a50a8d1e6640387fb0f3212d22a2c52f0a89151e29785469b6f012c6db408b808a022a7e3c0471f8d087e022821e906314e441844118d6e10427aec04b1eb91b2e35b86ca9f6b01247da4fb3806a3eca7d5c04b1f553f8e02390069f5318547f14fa78d723ea27cdc6bb1f4d3e2e0f78f9a9ef707d47c541d78092075a1c7c04b071d0e36025838c8717012c1c5439180960e420dfc037037d131e35c84c6898b1ae4262432b8d760caa265c6b90995130e35c84c289931ae426441a38a7a068a1b4c53b06d115c629c8570820b011c0824109808e0422083c047020d029e02280a6813b00cc04e40fb806a03ea081c0470205154e29b85528aaf14dc2ab456f8a7215ba2b6c5390ad915ae29c856a8ad314e42b441bd806e06f20e2c0370389070601b81c0838700dc0e1437180720dc21bac03906e90dce01c837286ef00e41bb43258d760c922aac5370aa9156629b85588d9f1adc36746c98d6e1b2278ec0451e39))) (q (q (ReplayFast.packedGroup 6 0x110c53486930215110e7ba85628217138453384431492042c34685630b320fdc449888f08a21abc837852189ca1492228c10b07ee28cc30a85390ac6299c34684431492114451f86830b32224c44784790932148440486d5067641f43eb906f06a9148620c87850f1a1104853836f14b512de34684b688a31ae4211848f0cd211c429086ae8887042c2b18a330836135c82a879d0f363fc45ab87851002223423c848f147e1a0c2288a5b0a5e17bc2219044911b1a3444686aa9e673ccc284456387ee158a446c58f111a17c452d436386c60dc2448c66b0cda29a452d84d711213e061a2908a9e6b135c4e6cfcd1e6a12b440389cc9ebb40042294f338f4e1e9480c8f231e653ca679184ad139b16f43694891883617bc35f87f7202212bc09a813b1fce289a446c5730b1e3e0452d48058ae61aaa2c3c57306f215a225bc58f0c0d114626b868d0842163c30390a70d560de43c584791e521e0c80c85b70b82110c3ee43f7821628cc8338615096e192c1fb8a690cd619c45338a5b0cf21b4c404878d0f463d7452984ed09c628fc23e84190d2e11442b983790ad2172436743f78ab60fdc52984ed0b0d1b860a28fee8b0f28fc7d48807203220243d1878d0d06192c20c858714ce11f434b89cd08a1161e3368fc487ef1854446889109ba161c53386790da62024403880d0f46406437386bf0bde0fda2c3c4dd0ca619b452d85ef0d7e1fdc791908f0db112de519861520ce12dc53386790da6202c40382610dc2201483386e11466185425b8a670cf21b4c40388090f461e34405877d0216161c80c8fc594b63c5e2f78d9d89c21afa2c3ca6709da28fc519853f0ab62234448847d08321a5c34d845107363f540f685870e7a015c1fac0a107820fd41f446e19466185425b8a6720ce042c52984f70d22367453490750dc1367630a867920da1b4a1fbc48309ba1a5c28485050d3606040c183f703da015c39e8586896f28cc30a90671b3a13b451f8fa91016201c13084b7100b29a427188050d92296c1e085f10b9e1744302852f0f8a25c41028f17144d12de25b8d9d82161a34519861514a613dc6ce86e18dc2296a7cacf370d813d7630a86e09b3b1a342c786ab08ba181a370c5f107e20f0426d836f07ae1dcc3b887950dc2150c1f389cd8ae60de4303c61b0ad112e60a28f14896f042c346859920ce13b451f86830d7a28cc30a85391126223c25b86d506760d0451382150c36273452d837706de138425c86070d5e3dcc83782850a5603141344607893214540838df702e2367225cc6b9097612e479886070bc5273630d868d0b1e1ab42b4856b060e0c241c58f9503aa0d7c7e281bd0aad12de83384ed147e1064085868d0b321a0c35c853910121e143c690a714b614bc82282970cd212dc214842b1eba0dcc084836f09c211046ce844d1dad110e14b84430d8a03cc15b89b51399429e346858f0d561ab423c830908a20de42b4856f0b923ed40ce8552a1470d7c1c5506189be3cf41f89061100142861b7844107ae1dd43c3509b8c8a3d52833d06709f1166624b85990d55419e5198a490c2a419c53390878cf241e684186d2a0cf292451990670cd619b45348a5b09ae17bc25e506789ea123c519810b0d22292435585730b1e3fa45348a5b0ff61e745ab90a309d21b22530c15501a5157e7028dff07ca3412290c0e92129042e519908720f2157c0858a610a4228fc1c08ef5075a42823dec43d1ae5148684390790abe042c0398a610846123484d90670da2201c1309019100a29a43de84c30a42173c1d883ab07722cec3258426a1430eac2728520a13741e408584970abe01cc3478427075642160c78528a0f3158c2afd085021601cc83c8107147e42845348a611466184c84d86d11016202440387c10f4609842af509ba10a41e48508a690cd6426c27c50a58c0219c4364508589ee41e65309085214229a408590a520f2299a852ca3314a61a3c33584930d560ee42cf83b514b60fc41b78edea14717947c050a194c21b4484fc807203242762708f38a0f3294c83c8a60a0370c1c3594fbf86820a6c36a87dd100d3d8e17982d68f7718043dd427f86de09fa2bdc66b20b20eec3574391a0321faa085ca611f7e299c33d857b0722042c17990670da2202440387a304c240644028a690d3611e43de85251ec614827dfc391203615ec1c8810b091e3efa84cc471212f039c84ac12502053efe3478367024a040c2138023071915ee1c8856394a628cc20583f11e010e46085857b0ac629845339085147e28cc1c883811f7e11f477745638af6042c5308531212a28fc34386110da2202c403877d0f82406484b8a4914660e441c083270ac6078484c8a690cd6426e2718f20a133224c4468891111e0c1c1858f7320de273408380a91bfe3cbc6d1810f12e205bc14683eb1ce60e9480e5097894e13e2837c1931ee53e7610085aa8af7042c5308a530da2201c80c8f9d0af613cc79e8f5914d13e7653086d1100e406440487a30d020bcc5338faf14b6420c7ce8a489f5f15dc34c457b94c21b4440390190af63ebc524505184223fba7d7ca3314a60c1c18489cd1e7a29a4335906f0816180430283f114b625c40e281a71c8115ee3478a610da20c248098a690cd615ec7d74f29884211e47944fbf82661282794cf2908a21e343cd472f8e5e) (ReplayFast.packedGroup 6 0x47ae2348d2c9e271c5c37f80f491b7010468480431a3a236c2b38b7f1702461c08448db9a4e010468480431a3a3c4c68d91eb1efa3dec68385571a5e150446d847d125947ae7bd91eb024a1aca8f5c1051ef6008435991e983e6075a2b2c5650ace1aaa7d9c1211f65479e0ce81bca3cb07c40ff856e9fa7070416f81fb0ad53cee32d865316760d7c30342a985523cea735c0cf01a20d52667cccf1c5a08a473547e18cce3f4a10cc5e10432086c3f050a9a15220228f1c5290322064c8ef85a323c318e41a686b2a3bf3dcc03b85a50d6547761478632a3b71a1436a5195a32a1fa28ecc5fd2215475e3f4869aa3ab47543598497093218ee80a86398c76172431c51d58812144c2038f730d650c9e2988326a3a719ac36543918d7e0e4434b51d1824a041a7e9c4cb07963f4a8e7c42308d92ff63778bfca39b0f041f351cb8afa1a5a3decee70f7a3c227d3c4ed1f4d47262668f5aa38f02d413a80951fea1cda8a5c2f52295471636a85bf062910ce3a087a3208a0b14219869aa3871a442b451c18b1a185c31851bf8d2a11028decb570f3946ee1ef91b98eee1ee27abc377076a3d5a8dbc1fb038946d61da8376a3670a6437651b1876a0dca8d7c58f0d6146b61c08fa910161df41f351ab8c1a17ac1ff8622a353081418a518f8c1a19e42be918f0da93d8e405880916ae1e8c2a28699034a3d8a8d3c65b05ad46668cc880aa34b06ec30182428ed31da43e9514da29a20228d1c57d0a8546863b487eaa2332d5c88c519f9e461b528cec2a701ee0b628cdc5750a8546663da8624a32f196435851959e461b4a8c9c32f0d8146467ec86d2a17b180c85e518f9fb2188a8c6c4dd0d7d24e649c8b248d4b1a948c5c4cf09ba268a02cc5a500b201da352c99909ae26b2350c6a50d4219a28c4c105230f03ac0748668a1bb16ac86e85b0a30b03d417e87550e09460e2ae81cca30304940f9830c8c571c9c0e546298c5618a42f1517f8bf616b28bec5190c6d1dbe33a85588e231dbc388517b8a063c228bcc0d1082945de03584a2a2eb032c2095173800e072a8b8c6211e213f762f48fdca2df0e6c377516d8b9e1784121516b8c0a45a633986c8a2cf0794017803f02221bc28b2c20107761aa42d85151817e45428b1c54d06e503b60768668a2c3067c0e0515f8a3212728aec54b0381456e354830c814b01ec0524081810202fc05351598c7a19148abc6d51e8e0c528aac1f703813f767ee86be9e3f00e478f44058746140c05d8404a2a715341bb5151810202728a7c42308e145363d18698a29719e434c87f10fd22d5c7918543229316cc36a51478dda1fa28a2c02d006200bc6a24c1998ea30642ae8c96a28717dc36051418d023fec7f587809e270ea4789513f8f46202289ec197035144ee11d81bea2730d0c34290f0a26f1b647a9850aa19b433425d8fe6a1eb048c083470b81ea1bfc38550cda19a43d427484f4a1eb43d458c4cff82ea33fa89ac67305463d242e88feea2671a0c36a44538832114a898c47b0a1144be2f890fca25b1be4381512b87860f7a894c6790dad449e33586aaa24b039c082512385320bba890c0ff05dd29de1f88a76900b11e4402510f8cf243c2866d10f2199447e3d08ff1089e2034886511d8c0a3d2288dd1150215443e274910ea23306942a25117834e151288ac3432015444e14c9044a223171418e510f894e13d2886c3410db21b5c2df86410639442e3398f48a21316e43625107841a091a882c20d04d1440e10685e2a203069c16150ff8bde17dc4d750fd86de151a87dc1bb05b943e61f889e68f930a7419e87c8a1ef420c36b50f582160d0c34284cd21e717d4878c6bf21df3cdc36b50ed84fa0d62875c10b21d30d0c34290130dad439e24790d4a1cb1a4433450e38cea2cea870c5c1095942e62fb90b8a1bf020401350dd8d1a15c286dc611216e20247b850a78cda429a86cc68d2189435e13e8354a1ab1a3c86250cd899a042c8668ad9218e201c1309054a19b133486650d384fa43461a28354a19f0d1485750cd8786106c865c4ad1fe2200479c50c9853242da863c6151ee1114e07f847d08a5431633783070d5d430e07f838108a91a26344868b15e943060908102a17f0a8c7f747c98f423fc4227880d1eaa16fc7b8479f82761f2425785bf0f3d42f60dd8552a1771a143cd8ff1208a20342dd8f70a1730ccc36250b78a621a2482250b585460c92859c09f04d142c619e829d02760c742e28ff6a15f08547cd50ad840a0cc481c50ab85ea42a63d1869aa11f083413e8246a11304247f180e9064941d614e8328936b19bc4da506f8bc2091a812c0ff0d164092833c127020d3cee10c8f3aa00301ac20a4fd585460b627e2c12302051f5e30a900d07e21f5c41a4f358dfe1baa653c1bb0c06156251fcf3d139b3ee43fd48918c0a1b22446c2111e751f5e0b9850a8b330a8c33445638cf22732228c80720321afa1fbc5ef0d7d042e08586510ac60fdc2288a490b3229a433884e314b6130c1b783c90fad166627084e51e1911461fb8ca7021622442288a668217158c1fb85991492042c53484e30d92173c30084c314b610a41b787d786ea3b9a085c10b14ce0fdc51986790c2a1b4c4039019211116660858a6707ee329c228c67908361fec3cd8ff1208a203414b908f0dad110e20d8f348217)) (q (ReplayFast.packedGroup 6 0x445295ac4e509711f6636785cf0fb14abe19692aea56717cc2be92ab2342445a7cacf950da940f6203903ca56317a433c91810afa202c404880716ae1e8c80c85450d320aec36051a985360cb48d452af8536081418a875d0eb61cd43a081a711820b0c956c26f05e60d42955c2f50cfe1a6202cc5a300b111462f48450a54f17a495342d382560b4a7cbc5cb1f2d461608b9184880b047420247798bd61de27e1c3c31f853d863428f60a35b18548d651598b764562229c68b08a50fb603983ec8fb707bc3ed5037853a40da954c60d23b549fe1d8927ea2ef07f48bb5235822e48d290dc1db24350a2e2ff828aa30707848c14fcd89ae3f327d7c67b1f5d066e29a819aa52b049c94a528783f64a1a8aec1fb22b948fe0fc923ea4870484921515b8402456a8e0c51f10b544f60ed913ca347179c8d14bf98b962fe2193c613064d44ee2fd91c0814b02ac05250ff83ee44ea3c0c5e921fd1dfe340877e8acf1a043c0454f807a153a1d4c3a90acd329e33a8ca69b6f0eac6db44118b9a10427d5c3a91f553e2e01b8f8a9ec30cfc7b09038a06f081481b4f2d8a623cb47fd445188a2476a93dc2a724f54a9e7ca91daa54b0a0488352a386be15a2950c6710d951d863b0831aa53f3c6436a51578b6616e48ab529d87761292813c1fd204d4a6e30d856ca53307dc0de5297877218bc0ff85b0a52b119c08252938fba1d1c1765291874602f436f528f876e1282946c6910add438e0de90e3037d4a2e3368552a513031483f5153876a454a943c54d03814a1608f86eea50717fc31a52818726105293fc039019601dc00c8372a4fb1a3c23b522981960272047c1ff24510236047808d0bc549ee1528026a4f3031420645998d76166293bc141027a3f9293ac3c107ad49ce32886590d5d116e237868f08b611b2938c53b0a72198c32b846d24df0eac1c6517783f20902135c06f22ed098e13585d904c549b679086cf0cd619cc188526b911a181432986c8a4d3203c36c5267898e132421184f6a4cb09f41a852638ffe2d5c2a3519b8a7614dc1b950098bce466a77cc0c120fd3bb614390089a4b349477c83e51dd91e4e3788793091503b607780eca4c300c41ce86f0a4bf0eb403b525d8d461a9c071525b8c3a102a92cc2bf0601495e06280a6a4ab0ed41b852518a3604c4252424b87764942120c2410ba2092a929c51909491c4608087110709494609892389e27140c7898184a2b704cc8ad524f82661aa41dd84a087170ebc1c5435f86be0ea41b8524d87661272925c397070549261008076a48f030405352458b3a17ec319524381be04128b7c04322dd003e007801500ed0036006801300ed0b4616882cb0cd1216e1db885aa4830d841b9523f8596070291ec2010b591fce58084d916450b4e07d82cd05a619a2043c1e5005e046c05d87f2810b021404385e2a24b11848925163876a458a8f3c1ef23cd48ee0388106852317fc1485125824e449291cc033018e01da5bdc4e116f5096e7bb84ea849f093c12d85e2a46f032c043809ca46b036415f80f4a46701ac039840ca463049c23081048e5b015c3aa82fc839f1cb40e7522f804a0702916c0e71f8d3dae0378f6aa457076c0cb81aaa1470ea4851522981a23dba913c3b9081d48963398671038148862268bb8987302247f24bf98bba48825c3cb8717f230e41608b8aa4473c8c36b522184924554123521f8c422f8a90ecb8502322f92906c6050c9e3d22644c2bd022e03d2636c5370a7228265048a0d0af2282a635cc6b18da0e746444b65a41a2d94603521b858244f290cc11d022a2e527cbc5dd0a7214f47cb81d6a42f00dc0198248a42b1bc434a87530601484e059921180fa02528aac5370a7a4552907c12d0949482e9058a12970f483c5c682bb170d483e15e82bf17f548360f381e117e931ae1d283a118d51fd60cb87f4a31f02cc05d8b5a992b0b3c9044b6f808200f45b74be997d230cc0ee8c1e97d307ac0f08c0c95ef2fa4643850319292bd63e2875d06352bb629b853915da2bdc2be8af498b7179c8c74b8f971e10f462d520b8aea285a904c5370a7a47ba5efc54117bd481e32b86630a7214ec1c68472a40b32b464d8695188947e69028be723f22f92902d2050a0614046485205990613fc64052038b8a12ca900c5370a7a07ec0e051ff98de10f464d4291852218da8fecc9b191a140c5f8428b8516080431951fb85d22e8a8fcc4fd17c51cbe3978274a3ef0b7c13251f588323efa8f9c0cb0819276632b864f077227628f8c7270dbd47be0fc81c098f315041614bb598f232542268bb4a3db14dc29c807300e216aa8bcc3b90c5e45e28f5c143027e009a8c0c60d0cf21b5285ec6752179153e01f854f19e93dee16f91e70c062cea793c3ad094121a621e8d2690b7033c206456786be0dca2a7c0431a3a47ac2a78073020d153e42d8d27008634740208d091ef634bc2a78105024233a421e90a31a35153e2b3802301be33a4793854f0cea0dcc46d454f8ace010468491811a1a1a54434843d057e346c683854f06e53c9e0218d1d1e4e236e21e8d1a90b7010c68e80411a123dec6978567024e0eb408284a101be19bc79386a70cda33a468d8d0d05be341c15f854110b5159e0208d09008634745c08b7f11b6049c23283ad020a008c8c38567071d236e46d80431a3a) (ReplayFast.packedGroup 6 0x45263ee9045100e1ff48a4530f867a0a7409d930ea77b19e481153bb8da6438640490e1100d19f620c867ca77314e42d38caca76f1e8c3c2844918c21a5a9dac341235140861439020888b11f420c87850f461114630887c856315f42f3867905614c6e98d8a708563202c404922516ae1e8c2a282b10d314ece85293af163d4a8658292a116013eee8228fbaa76309f41069349848617c49a442fb865a0bea99cc61d158a102c1f98c5ca55f41143cd84aca44b15f42978679101620245ab87a3267241128bbc34123011d162f890fd1b9a06942b98fd10c6519267bb8b010bfa442c4fa93af0d960d049578999051e4e9c1a8815b22ee1f347a8820f24490bee14d82050cf214bc2f981a70de619245ab87350e8a445c46082350586160c2c080b505f609e29d7c5fd0d9d4eb67b287b0a757201c7a291a8a753163431953a7851e0d529d2c28704c54e8e30182dea743102c1f98ec8a5a72c2420d813b25a54e7e2ec8246a293452435f539d88fa3b2a9cdc1430796132a9ccc6150da54e5e2ff824690bb27d433c8341065e0a6c8ab885d23254e561989142a72703e416a539182c2059c0418148a71f02040af538d8c9e14dc7c582d6a7172b2c1f98b2ca713138487853878102099a9c2c80920154b2e10692caa7073adc75f86951d0545ae273916aa70319c42a949e594060fcc4f2537f88fa3c229bec039006a354281fd255207d4dee2708a56a6f33c843288653028a139c7f793358bc21322989c2f306de1e543c290fd1b9a069434a82d501e61122951cb0913ea4cd452251bb8eea2d5c29785f12626401a38ec5730b1a373454a42a18b1a4a8c59d429f85420a7c36e871d0351440e2f8836f0bfa1adc30c8281220608341df916d048e069404991bb21f94dde09d911f095d4dd68da8377076218c29b9cff10ff54386822826121c14dc62be91a308721a5a829d19f0fed3c6678c90528e4b1c9454b51c58eb620248e247259ff61c9440351598b8645629b7c13b223e4bda9b6ceb71d5a10f46ad536b95122a749b4c67908854ae630c92b8a6cf0ecc2525365875e11ba9b1c47108de10941c650b5828a42d2889c9d72226288a9b0c4330ff94d7e23e898e9bdf34446ca816f1bdd4d761d88376a6b70dbc54a5359812609029abc13b1aa51e5e2678797203d46ce33f91b2a28f133c82a467d8cfa451c43e51038c0a4834881535587660dda7b4cf6924e94b8e20d92d2a4ab00e401b8558a07f4b8c92a469f8f0a1e8c34f869b0ae618fc81f8b3a84ff106c13f535389b613545445351828a085485f51bf9b9a0dbc8df531f83761dbc98f90faa69f176c33445b5853a16d2153c2a5054d4d3693d8668a697167c1b846458b86191418a45b5883216d2291c3ef0a454d260d290fca68f0fcc763514f891e1a3c8a7534589ae407a8cbc651232d4d0e1b79274a2431a2c8904c618ae60dac59d4b8f971e31829a0c68d0ad14cae1b7932aa67f194c32d86b0a67b0f043e2533b885e1a6a2dac68b0b694ce634b843123454cde024804b0ae14cd633d87fd1ff119ee33f82990865158630585790cf61582999c4e5028a3e9a998c0d901e94cbe2bc867b0d314bde09d92f698ff008c0128c7ea65b0fcc93a532b888e44ac079809302bd187e1b7852f078613542f58b570eea1f146e6861f07ad4ca61e583c924f6009c0d882d69c0f10f47035327a37244aa992c5310c261f12991cf9f1e354c862118668a2571354895531d8c1e4c7298fc36b01e6111a43ec67d10f94c761f98622a637183c2be85e706de0fcc8d187698ed2188a3b0c7611aa54c663ad84b3262f170482252d3a61e354a392c5310cf64b4a005c72500154c562b990bca5870a94961531384061f12988c0e101f54c3e3cd87a1208a113c2e1831c9d0f0ecc1b84d5389aa407a6a8ce871aa2354a986c13b25fb13541e192fca587083c96152d5a5aa0522985c03700660902984c14901c2059a92ac76f24aa154a653cca724aa42f2983c02302914c160768148a1f719d487d52ef86de4bba981c1d526014bae26a92eaa22719fc88953018d2220c297fc0c901394bf67e5901ea5f717e43e252f982a20b3c1204e879aa610ec21f8e869aa3353c21c8d50a5ef106c1e384b4a02f183c80b47e1842a400a10cc2190fc23fba97acb41166e15dc59e52f38afa2cfa978c7b50c4d4bae1b792eb203d4bbe2f3857d23461da431252ed8dda1ec2975d1bd0a8d0d861b08374a5d3163c973c68d0ad54b960b380c91e354b8e0da8026a5c319f423e869aa5bf04b407d438980960e2401352dd80ea128296dd07f04c53a5e09381049aa73a5c6a9843d1d114b66132821f04d93e8e7d192d79f8e11da96ac01f08594b4e20d87dca23315f42f39199230209bc405911904854b4614785ff0c6d469e32591a6a55b466495692bca59f2d5c3da8545044e1892966d1d1020e048416c52cb8c320a042ff8633048615cc0d28feca59316fc36a4fed8bde1512153c667054e3fb426552c789ca4b1626191eb098a131c21583cb004d130e21483c909854b0e0d881a2a5830a8c82840f787920f2c8f5802701ee058295fd2bf0cce130a95fc4c70986194421482d7036247aa108c5ff0422090a95ec57d257745348c051998c1a179c8c0857d233121767ca87f70b7e217295cc20d0bfe178a95bc6c11e6e)))) (q (q (q (ReplayFast.packedGroup 6 0x84420d84a716f63d8e85d84ae8d6b15e495d4211842e08447608b091ec627d47f383431d4a0ccc4cc827d21a6180c35a4f63a19e085a108c2171d822c24580908b04220a8c58289f506864ac2760c7bf042d084610b87bf042e0a8c14b867f16122c044fa852f05ea08442f78b030aee3ebc3f887eb16ae40643ee8543086a1afa108cb010a5e085c15189f51612196c15486171fa62dec951833313320a3c108464984fa4522217cb3b06be181a10bc649042e294c306842f210e2912189c5eb13322aec13e820d07820fcc7a8809307b9085e10b833f062610bc32493cb1893102c27a934715751dce9e38aba8627192410b8679085e2c1420d829d06261dcc85284cd27a51dce32482170cf210bc5828313163e1dcc4d4860508360a7429786ed0f624ec23b9c41b053a19e429786ed0f6241143b9875b0be640dc1b7912f045a44aa33dd3ab230110be189842f0cf641dc5274ac78846439233dc649085e294c10b831322ee15862be85e70cf248941588297138e19cc7b1442f862641dc217443185ea0cfc14e8679238a456433d442f8ac20bd410b833f0c9210bc925880b10122d5c3d18b2505624cbc58e442f8626139c3248217053a0cfc2b08c49065a442430282f50cf22b1c8c082b1257620242b987490f460bb4970869b2672071c5739045251a10c4217835f1d812b1e58f852f05ea19e456391150c2a0f0440588091f7e46ec3d1933a98930bd419f829d0cf231222b0c56120ee0c4a2b0c217067e0a74324856123652c9658f8f251649495e339833f053a19e4273916b0d9244242e782052225492e8c08ffb164946ce5018e551401158610b833f053a1924189856122d644222b0c3130ce6085c19f829d0cf2081427386c90b9e444c20b84230ac21f7440387c6a2270cfc14e84c9026a4f0c36b51099352269472ad225230119263498313115217f4885861d042e3954324888110fe271c4b68a4508360bec7bb8a4e8c93085c72a867906264efc3244e558626317e27393ae915708147b048a98bfa442c147835506a204bc186828b83f23f44145487d8e920bb2418c205065a3d823edc28f0e891586349849b0a5e317c23e8ae6888b0fcc538421794460d0c511867f115622a410b8a992302183440588090f821ed43d18445089620c454b85310af24cbc2b085670d2e0be417b82e3208a10742f586250c460fcc948876b2495154e82a8a70888b1e8c511867f06261a4c24d8a7f083211f497093c510fa317c17982e3052e15cc2be91131caa2a543398601217a154c22280f30fb520c68c088090f1a288c2298a7f0c36202c3da877d0c1a1a4453883f30bd6161e1e086230b0e0f9a10bc313144620c454b85fd050e18642ef86370ae629c4863880b0f821dfc0e3826504c6085c92b483194460c4c2fe910b13ae0a6417a867f0d26185c418849b14fe106423e8c5f0fba4a4c3f581c70d3a15cc2b5864b0d9520c641891088e3b288c14c82f50cfe46cc94987b10e39442651190c714e120c63488a23062617f488589d705320bd433f880b10122d5c3a482ed0e3b071c38e883086270c4c1a09108a6bf0d0c5114f399e723cdc7d4510994460d0c1894f679e8a4064884831486270c4c7b35265a366475a7b3ca9d144619fc8298a7086270c4c7b34f6f8bf64ea2189c3131ede2cb49d08aca9edf1ae41898a570cfe318c46c89ad1ede185c2ff828f274e4b44319818b077210327b7cc6516523fec40487a327b62cb499782f324c9236656586150daa4f5c405431386261ae43498f6f09364e7433f88d918c63b2c23e8ae925524ab4404931f885e411246cd31f0c2e4d7c2ff828f274e4b441a8930b0c66061c0c583b9051615cc2c68077121a2364297867ca63f4d7c1478c65263d4d7e349849b27924d7c7654f6f86264dec33f8f6f09c24ab49eecac720a7427430a9052a7ab1384956c60d08a13dbe33f92ad0c2e1a4499b93d50bfe0a3c9d392d106a24c2c7b78632a7ab4f2427093d4a55b4f2463286b9255a4f6e147931ea55b1384956537ba6f6294c9ecd09f23014dee18993c912da3a9419789c718ca108c35c937b08ea0a3c9d38ecf14a20d440ad869105a21f32150c6910c2e46a49eb8a070a5e0a8459153d7840a4bec56553d59e721fdc79186d50c2a261a98fc619257208348b68f7d04c94ab623a89a6a29308348d243138c8e0a5c320829d0536295c4e38ea5066225b41898a53255a460452788090c061e149bd931e86270a7452b8ea50626372c198896d22924e9c9e6c14f1d9d4e76349849b273a28ea8a4c29d26f53d9e9e693d50cfe3d9c54e8a890836135c6319148a7a316ec36a4f679ece2c249e593d49ecf318c9ea867f279a3d9c9ea93d1160a18345bd84509ecf106c38d90451fe21ff47b34f6f830e062c1458f6ea7ab4f5c52253cda79a4f549ebca5709ae13ac7675203a4060c72150c6750bf60a829eaca89053a29129e9d0e10f8d4f469e6867f16122a249e48999279e27d417a832f18934714624867aa79f17fc1478b0916f617d435f87ff0fee2d5c3ba8f230daa16f410691a5200e2c029e6c29d26d54f2e33f93bea7930814198939520560c527cdcf9b0ba2442a9e3c20525f70f0497d53c5883211f462f9044a7873d1c18e53c1a45a11da9dfc33d053a106c09d930f096a17142e08bb71ea9) (ReplayFast.packedGroup 6 0x90c6058532902f205c34c48d989ca063c46c80f71fad236627684e5031e23647eb85250a4e186414385610bc248dc246840918160c0c7cf816685f70bec54983430cfe414c5374c63831e0d62299c1fb20790c5e1ac825106a50bee33f833f05f60c5c7e9853290fb038496f4533a0a6278a18bc33f0cfe27fc17a83170a6621f458c49318c2e15b2299d181227e14ca18bc9ff062e2c6433f82f510fb0cfc14e8619050e239c4d185ff041a091c5618081218e099c40481c710f9239e19f91a9089e203c3b1d0c715850bee10882fb0ec6239c108818f053a0cfc9e4867f0c320a1c1ac82f3060a0c0c39486990ae6177c31c85d10bfe101c2048c0b105601da473c29d067e4f2433f899f04fa452458687918bde4e223b1c76316311d2e19f829d0cfe03fc22985610f220bcc3a548178ae640f431c43878b2a1a4430b83870ad11d8e0c78909120a15841828303207a1d8c4d187e98c324b423b1c2f3067e19fc39486990ae618e41a387c71586318c4058615278d1ca63f48f230f8d1586143835885f70bec19f93d886730bcc137835885f70bec19c453395ca239c4ff433990fe2b9218bc33f2302201c80c909d053a27fc17a853285f70cfc8c0880b0f6a1df430685eb05f6188c1f98ac285f718342b98579162a1a4430385611585081e36a8615157d073619f9181100e3d1440487a30e92202c3da829d1caa183415784ed084619fc272818f27363e9c7eb84c3026a04fc2e787cf062e16e42e18209040e081419c82fb208a1d943b185790b0a107c20e8729039a0bc401f86dd102e2c9449848d989ca063c7d38fd715b204d430a87cf040a03dc4dd41b18cfe0cfc84340f78b9e178490b85d704fa45b460581b101ed21fe1a188d88ac30fcc1e0837907cd14ce33f834323024aec40485730af21d2458a82ed0d22071c291c61b0ad50bee34b862308f2148a082c1210209084609b8ec11eee293c7a88a45083621fc44082110cf2158452985fd2216271c1a28a2305360bec299896c9ea33b0409b8f77149e158462f8a528ac33b0409b8211067615848c04ec1826e19e452b909d0fee3c8c9cc8a2e98930bd48914b258cea40fa581d1571f292b763fb85bf1eca40e23a5c74b05dd2b1e29c8ac691d3186c8e148e785ea4b82472c6170d2216342b4485d853a0c723b9c41b1ec51d162739378826f08441a281368e4b0054473471d853a04ec98793192405154e07481088a670a3c29945358bfe18ca299c5ff0a5e4bb43a242a185420c52189c80927a21f7217bc331215a0a8681586c48273185c7b741378e3a154c15081370cfe4efc108833b160a2b748c088090f1a114a09bc2a110ba1c742a987250cfe4efc14e821106762c148c0922510162c043ba90a50ce218042668313160a0a74108833b23024894580880b0c1a08143e78139026e0bdc321877285ef17ac8c088090f46202c3da860d11ca23a433f9045216e14cc29a8b030dba1a44217857325761a5c311862505f20bdc94845538e3a0a84108833b15322a249a99181100e09842a9471d8542217438e87250bfa442c30e867f0bbe15cc9df821106764a844fa836f22951c9614e867f04220cec969471d8542084419d8a9d151217f4365841b1eee442c3258a9513ae14bc14c871d0e4921768ac86bd054231249b5867f08861af4108833b279e217258ec6050d9d1ad62eb826685433b0492b91bb053a0a8433f82110676083413e91a520ee18148b58f510486020416f8f87164a44648d98b1d05ea1ad2592c21106762c94826924aa34b083433f821106762cb436b9225101620242f58b230eea1e8c30191a5048e281c565809305ea0f041f9869b07ba10e41ed52579d82317c54e829d05420a3c2ff86b90cfe084419d820d0c32091c121809b034a1b5c405880916ae1d248978b230a6e469495c8a0701160bd413381c705d94396872880895cf19442e784c885433b0415091bb053a495c93582110676460491288090f1a4a3483b845315cd4a362298aeaa4d7495c14e867f165a49ac57484e7082e114c9d9878b0a5e1f7292bc42324d6084419d860d2302202c92b9077135a4f5c2058acb07e6322a92bc29d04220cec8c092251646269492b867b236549ae59689a920ee495c50191c5865a10c28ddca99153a41dc98d8a9485433b0433f82110676317c54e89ad05422bac46cc4530f1a4e12150c8d90a6216ec59486d51016201c7a282a0a2b319fc108833b27ba084419d93d4a213183495350e59932411285ac57d259d421e27090f29fa70cbc2184c498cfe084419d909d0fee3c8c9cc8c489f7746740844ec18cfe0844270833b21e531265388987053a4f2210bc3890ae1084610882171892295c33c8ec1148a3f4c529860d20f13cee27384b89893084433c8ec108862912589c5e90d7d23ae1d8841291cf017407d45c183fa3e7a108c21111ce1704266821708363f9c7c08135052e3d8a2e0c217083619fc589813506861b5c4038261096a16f42e08fbb052e422a473cc49042e084484390b509ce27d458282f511d6239c154867f1fce3e040a0813d004e0d0c95e92bb160215cc2bc86011e762c0a85ad26b162642940a28b0113ea2c149598998a10f085c1088fd38d96194c8454c49842e084433f8673216a1b2c1a190f7068631245824211842e3e0414b8fe7026a)) (q (ReplayFast.packedGroup 6 0x17c426d84830fd610c44b1481781e606c400588171376081447c42a78cfe073440487a3054e40ca2c2c60d0c450a9e0e684db054e0a1c30c8573101a1b9c0d881cd0016278c1f783f10c6a17ec56842a7839a136c14e833f100e3d1400581cd036203cc41c831d026a40e42b988090cfe279c15385850c1a202c3da877510120ffc2f58627158e4c5c1ee4ac780fa27e611591c6854f002c0e684fb0d7203cc0d8867f053a26ec59b894d1296471424190e5143242dc8228afd0cea2cf464c8ac711d2117415349e78016073440686e7101603cc0d888f907fe278e241850491f3190c4dd8ad911eb185497d483990161ed43ba85b90b7e17141048205137616141ff8627238e136c1ee4817839a0cfc57c40f38f8e03cc17a81cd0cfe20243d184830d3503ce0d881cd00160cfc33f88170c9227ac30a83f10daa203437380f2902f205c41c87c7039a19fc40485f1107b136c3f5483983620734005833f0cfe120c26d88390daa18545684839901a1b9c28283f115a1205e13e820d03620734005833f141e2be450c85ff0c32090c12382df270d1fc61f891cc8fd71e8c41e47838bea137c878474b8c4631841ed4729a22212d236ec5f526791a7e1798303060a205a20fc28f2291107681f8560839b4f2c0e643c596ae4b2a0e6c00b061e073217cc3c309a23fda103c7c70393201c7a2826109a242c20cdc6731e41002e9e5883900160cfc8c0880d0dce1d2a079c48320d1002e41c84fb00160cfc33f829d0e5219c430090a50d96133447a88f9040e120c40488070f0a1e8c34f93b70d2e0bcc17c82f501e615cc4fd9381167642f416c81a506d60d7c4cf865b0882181c10285f9083a107c49c80f50c223cb437e83c50dba07240cd47298e52278c2f88839001619fc24184db08621e0c4f38809040d1e0e2fe910b13f110c61b785f10cfe0bd4218869b0fe21fac5ab878321fa0b0422449f9a20625624f1c83909b61ca44f186150c22182441c800b0d26120c8e2836f15da2afc2fe937522163b844fc82fb0b2a456c928856095db4ebc55f49e38be60814297883900160cfc33f86d51062202c40492fb13ce17f488589e293cf1e8c4fd883d89064c4c34d47299072002c33f8b0d0bfa120c88589f705ea1ca434d48399072002c19f829d1caa3ddc41e499385e6318a41ecb0109d21b3c79086050ce6266c33d89f69073002c10884e9275e1b3c79086050ce6267c8e289fa8fbf13a49d74207867e081a09bc643095608142f687c48017264c005833f2302203437381370e97120c4f3400b9326317c09b907709ce002c09a874b0b9e13243288f208e97120c273833f0cfe45a43e388090f461a6c17a84db0e95002e24184e7067e19fc14e8aed0b9e18143ef85bf040a1b5441e89af10722024855800a8fbf0cfc14e831d0f9e444c3ad85bb0fbd2bb624184e7067e19fc8b48aed040616fc2e282050daa202c4048b570eea1e8c34d82f51416257c26d900695db0cfc14e8f510639279e26d91228e971d2c4f38aed1019448e1ff8504a1cb0844241867f0d260a742258419093643943e34993867e19fc14e84e31eee1f649d786cf1e4213b42e786050ca21f1c88988090b8608148228419132639544c850538c2a08f478c90531015420e84186d49e333c6411e51198102099c16f81391ef9421e4c691a913d5414e32193c6a09b03fc572503f831e40842ef840708120804991502b860a15827e9c30520793e56302910a9edf083412147d989c61f627a8c44f101e1f1a760c3a70ddd2c0e227880f0ebe3fc421086d50b7a12d257cc3ff18b52bb63738f3e95bb0fe4282474ba3021b5430a89e685f717f42ef423d8c2a1b52119c29d067e455c3608add160507360d882fb042207347608233031e08f43498293051e13942b0830d00ca04ac972423d89ca063c1ac902b07de08f430c835905e60cfc14e867f0e962ae486383c10db62024403809f0e923d1417691a9038e265c189c20d04cd08f63a589f2846708cc19f8313047a19ec13e8f6e847b21fc4f9423384221a4c0c7835904660d64179833f053a1ae433f8693062639548c0823d25763dbc4048579041a1d243d182ed25c2071c5798aed15f2180c30d8f870116178a760c2fb04223e54143818f09da13947a88ec09f2b08440c7821105f607347ca45238d22148a7cac69306b208cc76084e509da3f5c29285cf22b6177a119c06d00d60c320e6c2fb039a08ca793c18f06a508ce11982109957063c1aa4233995609f4143826f067e19fc34983130c1a46047b7880b101208142f687350f6a1e8c3e786250c4e04d42b9857907de13940c7816302c214ac04980f908f23c9c119869b034a0bcc8d3835304a215bc43f8af899573e541898c63060a0c0c34984e5031e3f4c655902b207a1d2c471502b8c72493c2954313867e0a7433f8afd0832114c3c5878d06253f4e292928f0a4d3e5619f829d1caa08f47b7914910fe2bca7b7c87f132d08f619f918110121d24306829d0cfe08143e7813509ca063c0b1835901020bcc177816902ea34120e6c1cd05f508de11b823d0bc53d4606885269d8313b4272818f0a4a149c246840e91b337348d0869c801714bc4058809100e2d5c8228f451b9a44bc20f841d063a160c0cc81a90412002a0e6c211039a2362299c20d261617fc30c90210bbe) (ReplayFast.packedGroup 6 0x3f362d6863888831064220444788360dbc26a84469dcf17fc7e886368e17035c086870a896b19bc33984b5154e3b9c56d444188f61102773c5f10a5e18541e087c510164532370c3f10f7512d6339866f040616fc2e286e11636106c77389bd040a2ac485790bf067604d453584b50d0a4a7a773c2230ce619bc14085ff0dc22c6c2dc8203154e090c12381a501262ede1b79327225d1b86339866f176e2ac432982030dc12ede2df85b90ce619bc1118aa70c9e193410289bd25720a045358685067e45b40d290fd233e1ec2236c6510c964b5c2364953853a2edc81c46e589ca063c293457f8682433c53c42238cde088c339857f165e1b9455384db22b22b6a4a7c47b15fd15fe84e86e50c1a1fdc79186d30d0a1b641a090cf097b19bc51442238dca183425e866f0ce6088c58d909d0fee3c8c25e866f0da61a1452542238dca2a9c7e6822306ff179c270836f1fc2427214fc3410eb1088e3728fcd0c1a2a9c297866f0ce63b9c57f86831f5210644058809208a1df43ba8b5712a6253c4a889550bce14bc157836f07e60f046e6912f07b60f9c3e2857f044601fc1bf92b5053e2ac2773caa722b6133433a84ed1fae0d841b78ee6a2b71b947e68aa70cde19cc8acc60d0bce0dbc99687711e46453e369868514d53f363068fcd100e40643378673213a2b6a7e6c66f0da61a1451a46e58cde2b5c7e687f71e461b927e6c66f0ce642745a046e58cde431c53344bd954e19bc8a785ef0dca135c25e8ad68dcb19bc8a7860d1f9a201c36c833b154e17bc26b87ad026a1b9420d865326ee0c9453c47cb8bce133c1b783c30ff60ffc3e551578d0a3c628a7c66f0ce62b6c9b790cf156145368638a6aa293183436c51318ff244c27f0cfe126591b162708dcd0cbe1b12799c41b26552a9e799866f0cea297433a8f330cde433c5518685154e0cfc84e87f71e461b5430a8acea02f1a141194f33a19e19d455384e10bea19e479990f09f7304ec7dc500f8bd246327dccd531f724272224c02d006211227e1c5090a0a046c05d872c9e670d041a18a249553118424d4aa78cea19bc3398b390ca63e04552800b14bd2a36405880916ae1e8c5464a9f86820d0c5144a978cf245349de49db8af215d459c497f8b3a18e23dec22307bd0ac63de8aab056217f44bf81b1152d0ac64bf8a970f7a2aac55384e91eea066c8528aa913b62a7c15893bc951b19e49b8497f8f7a2aac26d897f1552120c7968aa718be403c5464f2da77a0ffc7af497f8f7a2aac26d866b223a1b2c7a48f211eee25fc55385e509ce2a7c30683ff151a14bc20d87fb07862a047e1879d04461f12540c7fb237a44ba53ac4dd090619e479947bda13a1fdc80887bd202e2a323ded149150242743fb8f2314ea13b421193990cee19e4554848f1e5a439c2368fb306be1ef2540d09d0fee3c8c5408fa914e9452e1d6838ea2932a5c84e88010dce1fdc79187ff0efa13843eb8a74a2471a3c3585117851e4e5a046c08d2609444e0448148a2230f946d451039bda05ac872c0811a1d42de1dc9248a16334b40b78db0a157139c36750878d06408a829c6790da540fe14c87dca057404c36c50179f6e29d2807c27f1eee2a7a3fac1db0fe93f4e08381030d1e461a7d7c66b0d913e6673b8d4d087a39c26fdcdfb1c1210f469e432b85560caa7b7c3c30f893da629b93b89eab19949c64f518d0608f2796c4ed229d3b862f991169933067c91f4c6186063182649c27d1edd20f62f887288a670d6431b83031fa51076299818f09ca3f5c2e7841c8a670a1c30c84e5031e17fc299820d0ac2177c41e81330256091c121852502c20264900813f09823e62642c3b7081912ae20d84aa98c307ec16a428b851e0a2a57cd2dd06191c76039871c95db07dc1ac4ac78af215dc50549e789d242924f1c33d063923e6300925491cb0a3c299483d830e40aa394c36f0e511fae2fb82f68f770f047b4472987e249d238ec06b081d1bce30783f90c45190e1b585730f7512ae26b84aa89df071c17844ab867a1c72153c1eb238d09ae9e386f2839b13a40cd41c98bd6405a0d8c4e90d9d04de7a282610e5103ce2ff861923b9002e3e3829d101204dc297867f208a03cc2f9833f100e3d14102831d1016002c25587c50c2a0722005c0f3040a04dc297880b054e06c400588f5158504de40380f3040a098440582a7036207340058693026e112c23f900f09f613bc56188f507e2324c64283b704d6103209bc0f3053a0cfc4038f45040a0a9c0d8800b026e3d545724137867e03cc15381b1039a002c33f8137162213448298ad0826f0a7419f88071e8a03cc102831d054e06c40e6800b026e07242fc880704c2202c3be861511ea0fc41e08f2d0c860f9c83d837911ca2c520e4c2a7001606c4079829d067e201c7a282051eaa2b0a09bc205100e098440584fb08161fac5618ad920f6183409b40f381e606c400581cd054e07244d1481787f2189a3f5c8f507e2322a218c3ff0bd6189a153c7c710160a7433f833f10121d24153852f208a205c3d180f30362073400584310b7208143f5883d12c51fae33f82f525560bb434d8faf0ae6071c23f89b72602265a218c2a7101210c415385f3067e201c7a288090a5e19fc40580f30362073400588f50fd520e61bc929a8fd720f484344318cfe03cc0d881cd0016))) (q (q (ReplayFast.packedGroup 6 0x139c58e90a513562c842f98a052352069c3ae8b5721f928161f08b0707162cbc273926c8fb70cb493646e9885210ac2e787da8b6f46a47a38f508ad7106c82243e19592273454d856b1fe24bda18dc6e906350f661f085b707b1236629c85370b591f1604d82408dab40a40c2438b8bea273454d838b065e0cc450289ab0c922c8446c8b2b0716273454d833113560a3c2b5877709c20dbc325841f0ae606947e887c4883f427432f912e87172aac1c588d91656273454d8caf083e1fdc7918a6f0da9107e4e68a9b040a26ac8c9841e91b329544e68a9b0c1a1a1419f909f0da91c6e19f92a88ad715ac5978801213915ae2b58b2b101a2aac7e4863d0e3615ac595860d0bd6316c2e3471b91b21ee44e68a9b0406170c10289ab04fa181412181a5225e2c8483b8b07083629bc38d48d9939a236454d4d238bd21b0262dc3c11591107e502841f20622c82593c20d18b515ae5648615139a2a6c69189ab040a0a1c2fc83c10ad6171c590853102722c9a691c61925a203cc1dc820d0bfe0a1c62dd1f3048d15ae29785f10782171a1c5c61515910d962b8856b06ca0e2a4e6c9cd1fcd2c960fd81be939b27340a28b06954f364c0b78d0e939b27345978aab20262c924e6c135154e26ac4e690a516422a048528b21034e49b24e6caab139a3fc44068b25a01a2b22257d0111e4612c425785bd0c7e1b52555c34314a92a9e1a28a5506863cc40a28a9789ea3b42546c677210529be3428a54939b133480f49938d724c8246cc29d14a91fd61a086d48fb70f2c59246e18a5e1b823decd0d1b1a05bc6f447919486002c543473b80821fd236ec28718c51a7e0a783588ceb17c46e684db0ce91a762ff92a48c97192c6e6467382b20b522c1c9cd2139082e2ff91dc8353340428a8d22833313947eb407f8eea2d5c2f7852f06de0f0436e8dcd225e0f7c0cc914d0b0601fc0d487210415159e2bb85668cdf28b40058a6e8c9b2a4c0058a4c8c97197c84e4647846a02d4118456983ca3fb22b0cf010a3e383a244ca7b001628da224d0111e510ea6534800b155d0b4613f8ac284e7120c108422396ae37320a0c673154e088c1688561028209cc8678aaf277a15f49128a97101620243238b570f0a46fa139c56105a2433c1399115075109ce55386730ac20b441b785f1028214bc4058b570fb644bc4c287bd14f5086e1a3863882832a9c111864d099a15841688449042219cc26a827302822a4c45e88bf1456445443f880b150e2d5c2768f251b9a4b145558573260505063398223089208441688561154e193426a8273099a1584111844904222a9c33986510c9612245268909120a445443f880b10122b945ab87a31e4a373410d8b150ae6050409e86170ad24c0c1c44273955e252c4a692b51631086e33c92c1217e09cc0c7821b25fe058a326ca8d27791586326909f044619e416886d30c2a0d0c8678a1c8913051499a90be85a30b441118679154e0d0424490ef20611226111800b089208445538673031e12242b9857d0ac20c0c182889d1132042c81e916c8ac31584085448984460d0433c8aa71b9a11f691187b0883b046c0c2902905f90b46111869d08fa122422482110cde088c0058aa70a5e19cc0c782d1113a22644ba8a43146e17c4102841d0c2a4c34526469d89120a1c11184490422264c1118449042212243398aa70cde0d0400586790c961a7434f8617266e318c1818305113240f431c857311b11a7e111800b0ce6299234ec6790aee184434e913f0da9122655382230d3e122425e872904451a7e55382230682002c34f919902151a7e11182af154e0d0434f87298016042a34fc00b0cf24ef42f3860d257a316c40581e91f1e02f485a87530e7609d2337c3410c9b088c33c8791154d09ce34f8c6284e309cc138872c8893433c22444bd8cf24ef489f91ca8893088c5538673089244540058807101a406437384830e523d0453d44b5a3e20742224c4b5101a1b9c403901910122a9c3948223154e1e8c33c90330b061604241869b0f0a19cc15784db0892226c7e144b5844619e436b9399068228721d4c6731455088e25a8aa7044640c43fb90110bde19bc95b864d044612f455384b5075240c2326d351042a42fc09a9345149512f625a8aa7044640c43fb83bf9eca3c8c1a0902e87531fdc79183be84470ea425a8aa70bde46343fb8f23219e088c1dfd1150979088e25a8331075212d455385ef231a1fdc791915904460ea425a8aa70bde46343ff877516ae1374327864d0bfe4ae410683bf200d2b5640390190e511f3679b86d88f8b0a3c94187cd07de024c1f047298bde463233ad1b90e5115fe1148e68875319bc1d490af14aa431c56443a9954e12d41d487ff1e2d0b4633a866f0ca2193c326864b0bfe0a3c985835905a20c0c1828ee71fa240f42038633266e16b21d4d0af22b642bc55384b50bde13841b78b57225e14bc3de8dcd0ae619bc2bf8aa7096a17bc3ba914d0a5e1ef433a866f0c963fec3e28ad50b7a18242b483df075208b4756516d850e18e23e2c7c5077e0f0c56084e51fae44cc55b515b954e088c5ab87db22b319bc4c5866f218e25ca3dec77507821ef447a47db8bfe1f6a8a6c5c50f7942be84f84b4a05f1b6436b85bf205d1eee1b787ba8a6717fc14785329fc33edc26b90928dc30dbc2f884db0dc1) (ReplayFast.packedGroup 6 0x30ea56bc6570cc62b5c2394b4396862d8a5a2cb63016e32348e08b44968f174c2e584770c652d1648f8bf0968702dc6464ad78756481a278c045006a195c331851702b2103459583b709e1247e05980ad16fe463c5a1891f168a4a2481a491f81662dfc5b8918f175a2d840568b4304a62d3476a8b590aba247c0228ad7168d247e63785370a7200dc48f854116952d1e0598b7f168e2dfc0598b71015a2d0c12b816d16a92dfe056808116fd300e637836b180615746094a558d0a0a7452a4ed58a7214ec9374bad87723b525b8d0c101022dc25bacb7502de2eb28b7c3970de145b61cd86f0a2b714dc29e8be921fe2d92278c47309e1456613e9150a27f31a460a512783d6078c0f48c07192a310a87ec5370a7215f42bc8920a18302e40598b4ea0cb04740878baea06b05a45a34c158086010460a4c97a18231da61fc11b187d31b664b922118f530ee60790351875284629c8c6d21fa40a42be8a1081ab2f745e9825317aa065c06a8b8517460bac3158bdb0dfa41927cfc2011f3d43f629c920b18d943be2e985370b9614e42d38c050c6d3b5629b85391da9437e1cc92849dab18bc82b4c6f9daa31ba860cc91089a2eca58bccad162e323243cc2e910f10e3e1d6838ea17f195c33190b5808e012c23946c98b96193c364472b808a437a0e5c11105d2072c17f872b0ea5281629c853b1409122e139848aa16701f405a8094a15f07ac8b7507580f60252832c2c101e900268c1855d00120e12564c2010d522b22830c04103c21baa002c0050129414e332864f05b2455281cc22d2279072e0ef82e903952dc605680b916e13fe67fc85cb0bbe40840fa8ac89ff3195c3278c691ff21ab2814c5770aea0b0a5b4d02902d205ac5b4503585d62ea202cc5d30b9618dc067805895f7195c29b85390c9e2bec356502f8a7214f40f881d69faf3f5c5ec5029974605d45b65007840a0a827fcc5390a7a07d40eb4bab974e2ee42ae8baa9faf47ec5ea4fc397c22f542ae8bec9f473e8c6564fbb8bde498c1fb4c698a7214f48f44793889a1e4a601cc690a82300a7d1cc210aba31f27a3ccad18de15046044c2d97be2fb25a0cb41185930e62ee866518713d0677093ad23513ca61dd8c049e4b08045644c0583fe2362583c5370a7a2c1a5ffcc0516960f445ff4f1797ae089c5ed4f078ba6172c31b4c4b96a6312c1e88c4c9dab14dc29d83748d8b17bc3624e69a3fe2e72701cbb902d22f3a5d0cba116d605bc5e04dfd8cae193c3574da18c5e0d626cdc5370a7a00dc0fb9035037d0e3e29c853b08ca0e3a609cbf50a82304a68bc5f509be1b1a62dc4bb09e930e693b8fee97bf2f7c5e94c29857e46125e6c6650c9e0b625d8c02f03ca2ff2595c53d0a762caa5c4c11d17f92d065c4843d18512cd62e5864f02b61b22597cc09186a08a45b145ab8a6e14e4036c06f00da16aa595d1eb0d852c861d9919a962f188461a4b0783ee06fa581cbed243e2f5a57dc6af0776415a56bc0e718712b4e1db841295930ee446c4aad891e449a555c5d10bb218ca537c211071522b67068f070a063bfa453c50109fe3bea3e9c679099e09cc22491d68ef709cc34d456d8fa61dec30781c9106a09bc85944778b46169403b41a988ee06a4022804b114215867808ef507ca34b223bc045035211dc456804707de42c42b0447789f60174030849d09b611e423b88a714de15b44504a6f9e7e228223bc4fb03520174025804700c2108c23b87a78d1e12922b6c7a70f4a09847918ad2835322840d4856d117d20f61e091ac83533ddc0d4450780ba018425241a980c2016c0d4840d0a0d1eae30a90528adb06a4456847920c1141e45881a9115a0064022804700c211e41b984db07e220f41b78d170eea366c0b787ab0a0d06a6289850d0352228453788a709da228c02e8061094215b427088be8adf1a342c7856e8adb012c024801900be018433590a50d920dc445885c90bfa0dbc45c90dd07e615b476a8381056129be26a81a890e7017403084a083532284289850d14de145402580150026011423c8aab035205a467c814909da228c07f8872955705bc6fe83e51c0529be0258045008e36846d283e519e1299e2c99340919f011c0258476919b233c466802693730a6417a84329293196c7d1494781be43022dbc04b24bd0b0e1618aad13722c5c4a489470b6e433425c45b785862ab44dc8b171292251c0a2821885870b0c4dc8b170b6e139c8528b3506822b5c5378a3f90161dd450bc4db10790b0e5a0909d0fee3c8c16147c783d22f32161c7c714cd08c64038f4510121d04405873516ae17cc102829b065a069c770903904620b0c32382c90a8e0e840f5903a937316dc26789b90ff61e743ba85b715ae20f47bb8b3493732d0451f85b794ce2b5c30a868506860e2c2db9083162d16de2728ac916822aac56b84ed15f625244a38f3b155a0d0458e819b137216dc50b4ac989c22aac2768ad715922ab44a4894725692b2657d84190c2a1a0c1a087f51012201c3a48ac9065e285c0a08a67053a03fc3ee82ef17620bcc7dd4ac9a0323fe22dac33f0b692aae3ec906516812a6e19e907494df403456b4a5588422c0c09b831d100e4b22111c223101528161d5838e939b0a6c15049ab82821ae42ed83cb26990f8635c934f09950e2e1f08b07139a2a6c555838b165e)) (q (ReplayFast.packedGroup 6 0x21042be90cf109201fe0d3841e8053004429788410afa08cc33c800b005201fc4258fe7028a09c203fd0cf0466002c44f857d046619e442080110a5e00a4005861509c2427403f87fe84e3110c42940299e5e0ccc17a829926c10046420857d046619e4032803900ce15e43fe87a300520c34008888510b20bd419982c50d35004601485790fee3d9442082330022002c9da8848802300a42bc87f71e4608cc01b80390022155c2aa86530bf610cc1388848886715e43fe87a3046619e43b7869b05ea10ca3b7c57d10820ccc033806500520c342bc87fd046619e401c82c508673e0443842c58e820bd414c8433058a10f461e40118af21ff43d182330cf215cc34c87f71e4600443b782f5111216349de888e8edf15e411980290fee3c8c008884910c21634138c86506864602014c5790ffa1e8c3ff87b50afa21042fb82330cf200dc01c82af0282433c433876f0aae17ec2b986990d2e00a445b860d0c460fcc44f4029823e00a40058813111e121c30682710c49219e442800b115d15e62be88410bee3672008c57d108217dc1198679006a00dc29880111016202440387c10f46406479786bf0d820cc42bc88950efe1a6434b82f305aa2124171931e802315f442085f7002236722bcc859219e22ba008c57d04663fec19d806300ce0194034855b0022210433c87fd10ce15e444a8923110a1864143800b04ca08544574867846619e49cc8866912b14c401b80390ae615e42aa85570bf605044478865066626e2433c7fd0f461ffc3e082331ff619e434c877f05ca21d2420c8410eda15f411986791fce0514221882a908308cc3b6882100162072119c2330eda2102119c57d10ce22543428233117624ac3df88fe92572254874857c90cf15f4199833110ce433c45d48198d0a254a2bfc4e9094915f60318035006600dc01c806912a224ac1b785db0afa210444a88190282433c8ec88bb05860b5419f857f148229bc20a83ff19aa08b471c457f806600dc01c8e2b1d4233341a3857e90330dbc0328035006e00e4033830d16b2219a2bec5db06de019401a80370072019c2be881d00162084867830d10320bd46a78c191c3915f61b78065006a00dc01c806716a215f4186884916b3069c70e8d45057a38aa2bec36f0e5600cc01c806700d247642d8857d111d2d461b7872b006600e4033806900162d4486791d9116e16c42bec60d0afa2d625a8c00b06de1cac03280330072019c034830d16a2212c1a2908b0ca61b2c2d8886517ba18345acd2ef19b208ac7554b51806e00e417a8b5092572544395892b16b20d1484586530d9629044918a6f04e62d8626d8f2c96a3069c70e4b418bb620ea59ac36f034e0cb4715495192a219e40328035006600e4033889916c2433c436830d1682300c59a8cc919662d4421b843d24c9300e0328069094a4df43df84ea966b25445b090cf1682019c032830d006a00e40348b351aa212846018e8909aa4ccc4824c0387aa3a6a59ac95116c2433c5a0806700ca0c344368c03182630bc01a8d57087a2cd2617c0350072353c60cc2c11cfd304e01c85191d160f4474a4c0392a2019401a80370072019c0348b61219e0c345a08c031a7e387421e843f07a2388471192531c3d300e0328033006e019c1868b4119792f8679786c10662212a5eec8590afa21925e3c03f21192ebe79f8f530f552eae63c8f42975318fc8114b958a5e41125c2c22b1c2d2dfe0ba8d8296ef36d467f8d7e96e337dc7038d3896cf00dc01c8a1496c3226400588bc96b32d140058b55915e1cac45e4b45910a1cac44c4b438bde17dc4174b41913221b417a8950966b0b047404a638bee401a520c4e91e4123e61b78f428edb09f4985472b8ce223e2388c4e91639176e1068605242d035631083a504f1013e0589260800f247c6378007009e2e8c0ad8157176610fc5c140af98de0dac734404f800e013c48f815717e1013e003891f18de013c0a68155170a10fc5f3404f800e247c331866501e21cac3b686630cca03c402780070bb6056c59a84c9015e02c4531851f16f605d45e540af8e562d9c637872b02b610fc5bc404f800e02bc02780d51482056c6378711172a10fc6484a6382ea2f1a388cc6f0e2210e45cb4a41923e1db65b48bc081ab31bc48f814d17ca10f45c2404f8a7a001c29b90ff123e013c02886630cca1cac078814d04ae0352057c91f015e13c65f28711170902be00386630cca0534078872b09e202bc5b3871116ed1cae019853d0a761caa388c43d18dd13c663781cf86d62d02003c91f18de0dac5b180b5168a001c5eb81cf02b22d020e7cc6f07aa30ba003cb630156247c2788007205e0d345d18b6d17aa0bac12b8bdc800f13c45b180ab123e001c129834d16d9001e2788b43175a2d1456b8a05123e013c029805118de29041a68be517aa3f0c5f0835d089a0e14388876d000e073a520c4f1123e0d345d144f196862eb45a28ad7140a2d8c055891f0152195c29c864f0d6240bc5aa8a4109e22ebc5dc8ba917562d62520c6570c9e1ac45b08bd889e340bc32b8bad0c9e1ac456b8a0509e2481429b853914ba298c5208c0318d92d8629c8be517da3f0c5acc69514c513c6829902f0cae2eb432786b115ae281429c920514c6290460c844d176a13c45b94b55a05e3f5c5aa8bbd05d230825aad02f0696) (q (ReplayFast.packedGroup 6 0x4410c4ad580223cea533c011258d28560089328871300441c449cd80224b924dcc0112589254e00892b492a3004481e494b80224afa4a4c01124f5250e00890268973004425c4933802247aa495c01123c5023e008808e924700448ef491380224752485c011208d2416008907c91ff004478d48f780224122476c0111e550a36008828c8f6f00443db475780221d5a45ec0111c511ece00887b28fc700443f148bb8022405245bc0111e2922d60088fe4915f00447c848a980223e12013c011004d01de0088076914b08ac1138cbe913f33441148e30913314bc81f47cd8f9a348a371c011076e1b8a44ad05d02f605cc6c247d389f61f4a417c043105d223e02190de8397077c0e54889865e2732442c66712911cee017873a90f717c49a148758b724532169cb2105a519561f98654809f00f402743658bae0d923fac6150fe921c62f88bb690db019445448678be24baa418c10d1061219606c8c8890c305047ea45998282166242cc14123390b760a082dc85b3050416c4855807e36c2429c14122b9212e0a092cc909305047bf484586de31ba420c5eb265920ee00883bb03fe38a2418c0d701e920be05d916e905b383c76881731a590c5680c8f450536464c2dc8314904305ac678469b82d236ba300c13b223e3fda23fc691266d0bb626d836f1db50ab641682ad07e2136c02282ec855b0ab44168821118e180440686e708fe235c26d80150026005c00c869b07fe317c466469b808a011c6d28d1f02de142a23fcad50c010ab641682ad08fe41b4300d11510ed11fe41682ad008a137c1f882ed9a3e012c77f83e51de50ab641082ad26a20ab430088d70c2a012c00c88bf113a002c8638955101612dc4a28531194e4f1c42342c58096011c34d42ad85da42944aa866d105a11fc29b8821002e017c156894d0b3a0b1431c828f03790ab635c8015002e011402383f91e0236a469084f702f6108c3478ec90cd20d14156469b884620ba176c2ed08ff429446b42ed905a1eac40487a30e9219e4349882100ba012c023805f106221bc23f8423107611cc348889d061a25141a182f525560a6434d82ed0aba3a3427e8e8e907711e434d82f5113911fe349805d0096011403084f711c6128c23f8d24906341dc410482d905a2312300c60122d120be3478472905b29bc7a6891b09c2246c537801900c20dc4416836f121a154448a8033110520b602580451db634641f28ed69057012c023842324f9208627a804b008a20842b08f0d09a2230a410c4f5009601142b088c4903b1fec8de8dcc9027403c3b9cf37210d0b6e0a082da8edf1184833476d845642ca395c0111ee5197e00890b6884b0e7401880bb02361baa1c1c02b01561b7a169c12d0766129424e86a324ba0b4c212837086b700ac36f876b07060d6c1b845878c1e1ed43be83f30b0d19561e0860f07cd176e13e910504c63ec47e845839c5646dc75542d782820b5a2bec11901763c4a222c3ff0889114633585730aea1aac34682b0882b004403b902703fe1ab217bc01101a2023c81386ac858b17ec2ce928a85430044023865484e303fc6d34233942e3f048a34069878e3f2c8a340679c36331c1168e6c80cb19ac88e4063834e285201cc61714cd00de1988cae806b0a645ca40118022160c01b402989ae17d484987fa802300a443d803700521384342801111ee408c79b8b12802300dc6138039002215445a1802900ca018c033806910f620ac47684e105ee0dbc45282c5219e214a014c03700520a8458987f71e461efc30680330db20d0443840338c1a0d0c2284029806600a401b801100721db43df80350aa22d0c20a918d0fee08cc4108271077d10561508037105a2154485836f05890a862708036806b1efc3b68033005200dc4898865107622dc26e832d053617dc1028341054100ce01a8033031e13940b34233806e004462085f717c21fdc7918233222a21c2119c0370eda004462088b5077d00de11987bf082a241420d82330eda105442290cf10da15f449981a7068a00d401b80391fce3e0409a8899052e3d8c1a18d43087e38ca2bec233082a004401b80390cda155c2c789430afa241420d8f8111320a5c86d457d8f7e08ca20ac233068a0194031806700d21cac3668415168a15f427388ec8afb3e0414b83450d9a13347f381350ee510561198745002219ac5208f81052e0d1436684cd1fce04d436590cf06de10542be85db0ee623da2edcb67034e21543e58852882b004433586cb0eda10545a0423384662d5445e80111882212c2ed8821034e2d9a119c233113208cc2ed881d046600446208f4d09ce15f65a2884910f610ce0d38a80846700443b68433046621148e9883a846708cc29780290d0a00d401b82050cbe21b419681a712a615f421b8d408cbf00a40088037007219ac3658b3510c908ce00882330e5619ac365892288671db40088433108a197c1b78f75082b1874031803900d220b420a83ff1dbd10ce014860d0ede00a4008866b1e421c6c3958205067e202c4038f452352216430f84328edf20c4436465f908a1cac417457d908a21b481b93ad1e8515e630686248aab17f47d7443389ce214a162d0b90cbe3d0a138c76d116a2082119c039126615444a5402998820046008857d108200a41198871040a4e543ff852f11ea21d2119c0290022) (ReplayFast.packedGroup 6 0xc5c0ff905721ba085c45480c30121041618388591eb219ac79084e91eee01943498f8b13360b640a98159185e065408290590d661a3c94a84f320be072a216c6d50601072e6c18de10396379a082cf7700ca19ac790830713360b640ac8c2f004a0d640fb8f8b10b23d647a485cb0b92474c35b81050d420eec216845921b90416183866b1e4201947bb899b05b205641ac857306a6054c0d28f5918722164274819f1e92179426690d521b24314082867704ae13cc23e854515be2c2c4438abc8a8b106c3bd8f1914e511f623e85449337196c1528b2520b1261e1f9898693233aa46ac843d1d6926268808c311e8525be11689238a82081a222c44514ee2a622b6cdc31ba218846ed419f867619ac7a485d10b923ddc79080650ada248c183835106a607dc0ac81bf033e0b624aecaa1151e260421989dc8adb474c2b686738686042a2b6c56d0ce61f2c4b7456da3a60d0c0858673083619ac7bb8f490ba2172419d896f068641ec130856d146119ce3358f211eee0cec7ac867306862714523866b00ca474c7908f771eb213a41a1895d12d63e040d3836f0cb63d5c71d496f9eb219ac79084e91eee474c4b78f810686196c5278805148925f634793650d551b3672d8e931c7e1b346d3496f868625761a0895d144519ce183867306a525765108a270f962892491d1e7038a0a0c132478185363d048d485730eba1d6c3598b570e820bcc5d5404f873a079408b83010ea649840279167008633ba3bdc13b1b7235ec0b78cfa80e301d4038849c8dbb275414c8a208d9b065c0e5425d84ba3c742f1456b87861344258445786760d52103c457040e0d144be445f865e405a103c4570676117c4d2856b135e45244039019040e403c4d9420792de117c4d2856b135e3104103899a8ad7248c653880723a626cc22f906b1349117e2b5895d08be26cc197901712dd117e3ef845e8ad7117c3bd89b1060e1b7222fc92308ae0cec4d7856b100e3dd44d9831512ba1e0436689910d06202c3da860d060e318c13786250ae61acc20c845f12dd1b36366892393621dee005896e8d9b26bc2b5880b0f6a1a3c36689b3155a15cc2f5858507e62622366c9af0ad6201c22b833b062a439c4ae456b88ae0cec8a4445f88f2217a22bc96f08ae117c4be833f0ad626cc80b832f196625744d2830709ba0d441a98ecf255a05644d789b505aa0a4c2ccc2a5037d15ae22b896f0d0a474c4d7860d1eb231e222fc45708be266c2b589b30cd63d2436685d1099a400c4b783431d9e12ec768456b92de427c88a445f92de1a1422f84431365117e20d845712de1a148e98f9b135e2574366860d053213349dd44578ad626c4139896f001625f43428343222a21fc6328ecb10123b444c8845f08ae1e8c2cc877b05ea25722b5c96f1362002c4be856b133621fc61d456b936225bc005897d184e43a44d941938ad61e6a0c8c1930322248c23b84970a3e18ea491c1930322248c23b840723c132f620484070e561acc317835699670cbc4ae8caf860e3c9a63cd079133526ae0f48bfc8ff30f244d546c78a161fe43634c419882136c63c87a51e46329e88a896e98f313ec28282731eb226c2620c3f9131130f60a78de498774ccc4c84c39854626d489a8153033530be0df830315d930a61a28c2789d21b323cbc2730f2d30667588d67058238fa609c79d0ff5300e1b79071225d1da6814876920112f86978880a857301cc80042b792b20cc44ea42b5856e0ad415c8d58856f351c15b8e2c81cb132407280fa97bb03646144bb781ae32225cac53107021de218ac32f06292246273889096cf16f42dd92ae96b314dc336866896ab4dcc2d94805903a201413f456983da15a25a8c603251503560f580d484d308541a28268968f40fc4034b45875649e22d9c80d225220042d9900d201645245a245b3a05616cc8c64b45946e28cc8e98a34810b021404e4ad58316061c23b49418b3a18c249ec68f091e2efa49bce471c7a1574709491d8762243e065840e91e313a42aa48c9805600c41edc3c10bd60fcc1ed4887864e3fac7d4478f8c220e043c7485f81fe3d747b8483381c64b7a40ac6a906b108d61838c6281ef03dc4a0823511e2139c9d78937006241dc48e8f4d127a468c3d88f23102a2b548bb82b08ffb46e47a1423581ee2504015802f1eee21c448e40f781ee20cc2fb8815046a0cc415887fd0d7e133426b84b911e11ff607b8833046a0cc415885f71192205401587ff0fee1dd48088fb711e2254c25c91c9121d08d63fe885f01ee20cc2fb88c9005600bc8a187ff0e6a08d410282b126a23f8447847fd81ee20cc017802d06663cbc3fe874105920a6444340f781ee0ac42edc3451fce176c77c90d281ef00bc01680f710be0cbc14d82c90e821ff4163c5f5232503de163890f119200c4637802b005e192448e85ef1f762d1426687b90eee063c1e084d907b623c41f986b901ee4ae449b42c7919200ac0178031058e0ac41e085f509be0f7c7dd8775123a1ffc324919310bd0b1e13e802f005a433c1a2908b1fce217c2ed82971df20d3c17982c70e821ff479e4b45805e00c42a34b43a4360b043918b418e0620c2008c011168d2cd600892769657004461c4b2180222caa23bc01108ed26ae00889aa8b6f00442db463b802218ea299c0110a65085e00882168433)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fc03b49af815a34824d2d22d02c121d61d88874831b08145ca41898312063403b499d8a0239d24cdcd0b1bca05bc6c54875819621d24c8c2e90e59261e30d933692fb37444be8e048fa70d6409887d292fb05a46d4495d83423df416e4923a12e057a013c049004d08a611489229217006c04e489f81ae0402443cdb302de34ba013c949004e067416e4875801a48a2438c04322d9217e1d392148827187420944258dfe1092084c46902112176091885590b2040a402c6030cda2cea3fec12709451fbe22688de8fc704c492647d3831601da3c0c4d314551dee35c84f2847708ec97f475f8ebe1dec0f581dd1c9d1dee3af8e4903c239923afc1df03da07a472547439ca20774733408d8bc61304046473382362ec2303c5b70776181a36ac1e524b11b3628782b88d43106434fc68310bd19de20d87d28c870ffc161462f9aee36d40b78cf68c47188c0bc816d02ee33aa311cb7702d605a4676446f8c4611bc0b48cf28c4736e42378d028c0318043118ce3079e336a311c3d107a63b92300cedf19be0f5477f458399d20f946b2406780ce330c44f457b96ce4eea2b2c65b0ca61ab42cf85a100ed151618383528a1313441e1860086af32f420384090fc61cac149835687af17ac3da877507ae190c31144b1827629520d6c20d0a6e180c2f14037840a00da028c20506623d82002c8310e061be439181af035a014400240098e4e1dac00444a981960ec4206425581a218bc913423784aa0ed42a68f8b248208da23ec131093911c630d92e888df05ac5bf4451834e2304399912e888311ec7af908683af106434590c2834306840eb442181fa0c8c0b4816f19f10d9e34286810d0628f215ac5031ba109c61ff898683eb37a474c85031d29067e2a691b6832b1e9428441938ae646aa048c2990d0a4eea032c04903ea01da027cf59009d018e756935d1d65013e0ca819f04e23ddc031804f03262a2c8d4844f101e474c8a48b0c809f3dd40ca806304e2013c048819f23a601940d383671fce0ad21b3c1a723521d745ab912e856b19ac7a485e51e4213347bb895d15120dbc89783ff0f721e543bb87890faa0f5c1ec84410b7a29f43478f571fbe3ab20cac0630cd601940ca8a41133106560328f77040e474c031899f033e19ac7a485e51e4213341ff91490346202c23c87b50b0a15cc2ba86ab0d1a2672031c0630327013c7f3406383260f0c13880910cd63d242f28f21099a3ddc8e98065032a0ad429781a712ba183420d836f225e300c43887b108f23fcc0318451044a38bc8da8582856b064c0ca819f0cd63ddc5aa8a41152906560cf827123521d7c7f8875d0cd63c842668f7716aa29045ab905511f22b120c9c19f04e2065414d806523a63ddc103852f0cd60ad434281930ff50ad64b8860d151a20120cac06523a62604306819f032a2592138c09100ca09c44ac91d3012201944af819f0c1a2a340328f77040e19ac4024271809e3f9c048827113aa3ddc4fb836f23a627ec0cf866b1e4213344e282b5148227d215ac60d07fe452479187ef115509c60278fe70122067c3358f2123a609c42748b55140509c60488f770cd609c415a8367148228021b3c2050c3e304a15ac0910cd629044eb4271833e2d52031c1c5236e0c24359404f8cd629040318135012219ac7a485e51e4213347bb91d300ca013c138895b14062804297860d1aa60dbc43392fd0f3a1dd443a4271809e04d40cf866b1e42133410fc5b31fe2407a027c063009e11e4048819f0cd63c8426691d313ea27ec1ff81a39ebe4522031c0651eee013c23c821f0cd63c84274819f056a0244138935523a6018c13f81a280c7018c58042b5840e09fc4cc4271838a0c240fb869e843f02443358f771e4201940a7821f038a0c24576421f843e3af43358f21043e013c0a98f7726aa01940aa91d31c8a0aec1608d55196a35848b2896f1ae1087e27d84f4842f285c1b787fc8347293c0d18b1e8397081442e404f9eea13d43358a41009d04160828cce834718340cac685210504160828227045a3312082cb851981013e3358f21029e3ddc335810500963d242e586b7009e0c2c7e991d3081602440328309038a3c840a98135033e17447078217032a1a3c4be836708e21cac2b2866702aa068c485808901a60d1c6ae8ea31c6a3b1c16089e4832b474c335840b01223c8426681cb18320ad40ca83f30782294c5828ae90962108485d41058cd6013c7bb809100ca0c240e28f2102a60414016802f1a8d04163358f490b961adc027830b1fa611bc8e9840b1eee02440328309038a3c840a98135033e133470781050112087c1aa8345042e072c60c82b5088a06541f989a9163e0cb43c0410588de21548e9840b012204140e58217a2f63c020e5c40b13ca271c13889ec820b474c335840b033e3c842668f7700ca1a4c60c82b522f604140cacabb145e2acc2108f62820b12a41f9834513522c7c5298a990462431a027c1350122067c3358f771e42474c03286930d5e1acc33b868f0d1a46dc2748153029e46d41a9835904a2095c82b83af07720d147f184f30d9a1114027917b13ca264415a832d25c62662027cd031a7637746fc8de70e8602c40274091860e19ac7a485d10b9e17247bb8f2123a613a442c810505ae469c16a82a5218a15ec82c815301f205640ae849d06b2) (ReplayFast.packedGroup 6 0xd7c77840e181c2444c3b541b38366359c27b8a6f060e11dc2618143137225245c282d702a206d426183750816335a0d9cd6708ee06cc27b8135183a102c758844513ca4e2c138829b0bea0c6a0d9c4f71ace29bc0d98307027e28544a5455995d629fc19789ec836711dc6b384f714de130c4dc8db30cda06cc2ac934b16a136ce26183751bc236cc2058ee31dfa37749ad4db39b66138420c8aea9bc33aa475c84391d6936ce2708db315d62c8c5968a9d0d0614bc3068fbe9bbb2794197938a88ef359c23b8a6f0fcb0a1c66144779ace13dc23b8c1d14de1f9469dc5fb0b3a177a3f2ceb509863ae41ba84391d5111de53785ff051e0d647b6830b01e6186481087e508ed1b7669d86dc9bb70d0433d4cf1809e29ba5d5ccf1175637ba6ebc96d067e25ea138c2711351375635986af0cda46d22acc6030ab136e61a0935e983b37546dc83331839375650389d70662256a6dcc9ad065a2a726dac30714dd0dde1bb837500ea48ba6d9c4e1140d36be040846e8ed7490c3b54da79e6e403a1b2c68d06c91da64c0833313b9182e305876890bf047c42f4da581962e526cec1c71535365610a83451dd9363616b91a70cce1fe42644d8386820d0c5154d8180162992069c09b01a5359e27b8d669aff174413346998cf2465434c4d7d9946326c27f8bf0975f136c2418bae915b03ec47f48a7914e22b26b3cd671e1935ee4039019272935e699f82d69aef13dc2624d7183d61bc2453c8a71c1213f47024799878e1e6411e4d679c1e13fc7844d459a8a2a726b0cc6f06d630246108b871e8e48aa6aec6171a8e3f325adcc6f07aa0f3c5ad4d598ba6172c87786309aab133c20d857a9aa73bd4788855d1cc134461dd83b70c690c6e102831a99e333c40b8816f1a2133c66ca817319e119363268b1a9aa304b49b34d4f876e49e26a3c3bb076e18e263dcc6f07420e5463d42f58cf2445417a90a89a8b002c52b4d4386de2432415c4bb1055350622792689a7f163c4024d3b853a0a6c4e24d3992f22a2c03f89d49a5308cc1034d259c062fb2691cfa312411a6e022869a9a3f0b9c6ab4d1984b209442b847ad8bd21eb23b5ce0b1b5a05bc694417b8ed605ec0bb817919e905ee67e817b1af91dae68a8d9902ea372a1c2c76b0709340e3648cf799ee328a680d07f19ff42c47074cfb9abe34cc0bb8d3099f33b3c6d781771bad33de5908b7a8f9b18343e6421f899e087a258c33f09611b5608b86d4913f17a437945a1821a227a0dcc5a103710d6e055835a99e717c4799474b8bd61d2a17bc3b705ed035605e80d4942b050450a4cef856215d45524ced9bc636240b78d08987730ec7644ceb96f6328a670c66d0b421ab255ec43f1741079e55e81e697433ba45d08e7099bb3c048b88e7a99af335c77e8ce107a23b8a2bccfc91fb215e266bcceb19ae0f3c66e4ceb87a60f5476e4ce78b9217441324ce383ee07120dcc1b916a1336e016903a99b32a2426c8a9c86cf18341b38cd5a322189a667c5e70bda081a0e2c59903892ec65d88e0a999b417c7074cc982a211ba662c1511041330e18383588ab306cc2ac4cc1831e126a65fc1e503be384a659ccb31cb132f608a811b1aad11be2378dd8954f2a9c6f64887910e3842639cd8b02e239ba05dcc6f17fa02ec1ca8c72996b02b40598cb099670ba46d144bf897e4b524d9c9b31c09329e3f1860098ff0d243564c799bd236141748de29743188476f4b6996d22e82632c10f02363632620cdb31b1618846d44c3b8c423b4a61cc2eb05d23a12619cd991b120b946c64c31839a2c7448580fa985f0c1c16b4c2786620ac2612c1570c0130666908dd102ea36a220ac0c90829304e5fb856d02d225f454c86211b65300e6638ce70c42337a251c06100ba128a55dcd4d1aea18846b449f59dfe39e43108f0e904327d44108cfd02de35f2410c16b02d233d234dc0c308291086706869b1bad0c8e55d842110420c8a5fbcf831bc92ec66ea81691b592eae6c0817b1a012e56041809c85b712ec27541a19efa068416d459985b2166416a40f18cca198c0784b8592920b625bfc06100ba1272562c06f00d6128255dc4211af1079e55d8ac51c2a079c73245e382660c32124c11b1f5908fe2e585dd049108e611c823f0bc52dde2e585dd048d2cee2e7906e95eb17249cf400f840a2bd2006c00f00192c7e44183f910ed276e4de832f13050d3e4ed92f316650a26144834e961707cc0d04b058c3a0ffc4f24abb958a2aea581c61d0a72169c5814b01803e4c1a576c1711b592ba66378241169e3094619896f17ed22d603a830c81e303c445a4adf8a7631fa559c3b722e902ee01880bb15652b160f581e303d22af47124abb95762af60ec8f7b0ebd2aee0f281ed1c312ace1ce8bfc87070e0c37d80a4939715744e541f1809207c403b4a999532370a321c643071526d64da865b21892ab66858dc302ea362a54ccde502d2362a546c8951a2a37cc0b78d9884271744109820d21c529f605b80ab1a41217e0f6885e8c5f007401081488c47188c44a862e935f02ec4d7400d801a052253bccdf20ea348203dc3d1012a01ec68d4a5587a239c237ec6fd0df60fcc0524a3d947a3c0c1cd8eea947b0e941cb8ef6944f07dc0fe82d49407003404e4009873600224facdbb1a0a05d46c249b39a4205bc6d449b1808a)) (q (ReplayFast.packedGroup 6 0x4cc58b85d30b9618dc7a486630cca14e429e853b04d6124c59a84eb12660f841c68461127203c47d18097115d09ae0088b8b16e6195c32786ad16fe2cac1358307241109ae58b85d30b9618dc2ee86650a5a14dc29c824305ba23b45668aef16622a8450582070832184c343829b04d52e2e008850d19512dce40a801096bf14046464b53992a09125a7cc6f0062247c08a8bfc966b31bc29b836f124d2cbe08a811b17152c962d5842598de2fc46468c09173a2f4462281e5084a48d2122c5dd0b960914637836b0a6e2cba476cc6f172230222d5cb7304a63052008cdfd002204ac62788ed0b56058a4eccbd3185a3c5c10348ed802227640ae812b0cae193c3558b2511da197c06f80c516d12c960238ba695ef013c56bc307183923b632f80c511d927660088b4f18de14dc2e589d915ae47e47d781511a862c845bd8b5e95af00440a989d8940b08fc63785371b21276663785ab190216ac0088c95047e172c3278f490bba19947f791fd073e2d3c6378031123e0c1c6348c1d182230fc5fd804103b62ff22d5c011169e172c0ae86c304533ebc6754011802235f45a785aa802300445f841e398de14dc5a98bfb0452314a0e7c06100b61032008c5370cae193c3558539039e27647ce861d175a247c00881551b8e31bc01885dd0b9614f41238b25186a0c2c6348c2103c6410c0208ad7140a2e9413c4011839e2d3c0af8011175a2faa008c0cb0bba0c1c90483090616172c1218a0300c2004420548a9923e2f5c05a8b48839f2d3c0e791f90b5731bc29b8d431642172c7d78b7b172d073e5a781cf009e16ac16d8af68b570c1c0278c6f0a6e05545f28bf91a862cd460e41cf969e177433281cf009e0c1c7f791fd171a09f460e44f198de0dac2e5853d03f2438a0e7cbc51e0e0e7c32b864f0d5647f410091ed0b56431463488a9241244fc0e784f0978b247c5f180bd17ad2d3e6fe8bc5169e04ac627c30726212d3e6278167169e195c32786ab175a172c5e285dd1b4a090c1839200989f2d3c32b85370a72193c28786ab13b208047ce84091daa49c41508bb50e562f56637853706de23725e2c6570c9e1abc5a780af0256195c29b85390c9e1aac4ec82011f3a10244a882a1174f01145b44ba598ea31ba5a7c6570c9e1abc0578b4f02a614aa5a7cc4f015e13ec1838c95073e14e429e8fb3000e044c8f48bf51bba2f545a78347174a05c40b48bc4974b2e940ed8ba69bbb31bc0188bfd19032f8c1e88b48989f02bc0ae852a97ab2f4c0ed8bd4985730240ed8c20969f31bc0188bfd03c62d3c1e88c2a987f2f6c08e8c4e97cb31bc62683d116a52e366378c4f087a2e32278cdc718de00c45fe84f0839f31bc0f181ce822741940894ba3974630fc5f24b73808600f45b9439f98de0e741cf8c809b8f486490e4c8398de2d7e64183d116bd36d66378c8d07a22d8a6d9c1fb05ad36465e98bdb169225bc5f64ba3823e04745ec411397ca044c5d14bf5808200fc5d341e383c607745fa48df8aba237a486c38b121a15dc4884b2f9e8e2cbc10347438ba6172c3a14d118ba6172c688863291b3018402f88d89a233c9431b4c33a27636ba175cc3305ce0baa3fec111023636123a1c4610ff918b631687428ffb34443fe4c7198e236445e342b5856a374a61cce57187236626d8cebb1d6e13f475948b580e622d26d7c63922fe18da63ac395073e31d2438c1e110e136b60f281ed1c8d358e01680311ac5364674282eb85d639426c6cf69170e28426b6ccb50ab232ea638c11118e132463338472972f2e5c21e8c9098e30b9c5e3446388c631c24eac9d513f9359e08b811b1a6d344e24a849300ed2c16454847293cb279427d8b0521f11126099849c832b11240ca49d593aa002c4e24cd9877619624a0c5fb1281335e45d835098771a2c01a4839907211525d8c61b26812db64c5800b12cd1e4629787ba8b371e4457f434f869e4bd20e9c1d30b364b9a5a8c28d19852c06092918895db19e43418a8494ff27440058a1a8913122456d49b9878217ac7c9494f8cb61aba2c3c5eb0b0d1d2e1e0874a92970a1c92246c1a0621b042fb820692931a3433691ae90c31a2c14e90448ed71cac1ac4383807a0e0a32cc6510cb21ab237acc3b1cdd1ba60168f3510c918b60ef81e91c9911ee23d8e948ab332d40558d04897f120c4a740ef81de12fa263cbc102f22db2261c86116022e1215ac2b51b7512c60d6820d23ed11ee66f8e751ad23acc08c8dd088ef07a48e3442b83f607121bac0b503d20d92127cf1d0c5a093a1b2c22b0dea1db208cc865225a1db2032c3b500c903d608c80f4847311ec4f94085819208e404240e19da205c46d8406d9ace33c403684f701c2382c1a28ecd21122bb218dc28721a109c66898d9702de37c2070c06d09722dea036c4f700da37ac0708dc708560582036c0e102c213dc1ba84f701c2058c18d8d67183a29bc183827100da1a9466c833116122bac2588a5680db131c2628d8d07961ba48cb809d1f160d94036442ba48605a46c8431b9ace13dc070831b02c22dec1bad24317610c6e0b18161098e1314215831b1b6a285218dcfb31b5d09c618389b50d660d640d9c0f90b4622ea070c1b309ee359c1388b7b14de0c1c42c80e1272109c60d984f71ace2dec75c8f050ab203849c88d6d01ce10f46d68ee3089a) (ReplayFast.packedGroup 6 0x2ddc04c8155155203c2132c5cb0bba090c13585cb0ba618cc1328ab3162d099600882c30cca0b7429b853912721a1c5638cac83cf02bc00885370a720eec91e83588353006c5b492330205044e637836b02262e3a0b6c0110a7214dc2d38d110ba6172c6d086368227131c0b6817316d5025e08981a903ce2eb428c851d09f605741368ba306a6094404b8bf11daa2e942d5826484db2eb41a741e78226147400881a903ce147400885370a72169c0ae8b5306b106a60d4811283cf34441ac41a98a3202ba089cdb502ba044c2e585d30022199429b853d035243fc79482dd0c62363408981a90a360d1c86b8c6904d906a608985cb0ba6143428d84fb002231bc1b585370a7214f48be85a718d60d640aa81a922a247a48ad8b6f0c2506a61ac80110a7214dc2d38c6f06d631ac04c80f11f2e0e3c8ad913f17322d3c5f84113831e31bc0d480af03ce044c1a78c810226247c17b434f992a20aa089c011180a0ebc2d585390a6e174c2d392d1160e3fe41cf84fb128e001c0898c6f06d637745ff81db169a0f4460b42f797460e7c27d8947205e025c5fa8ddc83cf02bc5958153035213a427d80110a6e0bdc23d81e716922f6c5e08b0317ae0dd45ec41e7974617742e58247178a0e7c0c287171fea2f940f38f550ebe37740208b4d181a1db45e141e79746172c2e986350bba091c5e2839f002231bc1b585370a7214f43278fb30386079c69284251bba0d3c508852d065e208a23dc2f70a6e325457491270b96174c31a8bc509f62c5c4a38425873e14dc0898ddd108a24921dec0110a6e14e414385a685ef00442e985370b9614e431b85a6854318c46c641a982ba05540d441f989e20b620d4c5370a7a06a487f827d22a207e41a9825116de10920fcc4fb22a214dc29e90ff1b8e0e7c6348b6f18de00c45f88c2b03f10996637803103f3247c5fe41a98a5200442e985dd0a6e172c29c863700b2169c0d4915118d2099a0d4cc6f06d617742e580990136090c07881f905420ef423491d080b300442e985370b9614e431b85a7162e4814161401180b206a402d82650022147c64241a98352172c7d7847b05ee2d6c0d48c8285ef06a402c8045008e00440a686c316f60bda23dc1a918de09940088515193e0f3c64341a980b2195c2e985dd0c9e06a423d86ad175a302a29dc33114c511ee008815b03520994564834d0b96016402f85dd0a6e14f412381bf04d506a62e5864f1e9209942ee86650022053c7f7847b00b206a40ad815918de0dac42882d920a62fe45c3886f10360cc462542f797962ecc0ba8b7884530f3c64640bb976a2f5202cc53b002202ec32b864f10ae04c417b82290022215c09880bb0a3a033c32b85cb0c9e3d24356805915a5215e6fe8229802202ec0678229076e1caa114c011025e02ec067865f17d502ee05d88571642172c11448578022099432b864f08f620ec3568851869a004223dc01102b621442e985cb0c6e056429e815b0bba091c29b866505b2070c5c3814f0a36279423d48518bba172c12386a909e209aa132c6570c9e0994357484f86de283a29dc5cb1f5e02ec67b42d78872326a132c011069a00442e985dd069231a413240bb831e004204bc09703da078460740979886077c60f4011812e14dc29e80bb0cca004416b90ff0bba2bec88b8b06802314ec008801525be025c8aa80bb0a762e1c427885110ae025c32b864f01761ab45d683f11919214629d8011109e14e4431804b091e3ef4428453b812e195c32780bb0d5a00441dd8afb11da25bc29d8d0292df199416c82d7025a366a29dc09722aa23b432b864f01761ab45d685cb1e92004429c853d0a7625bc24a812d09d6452c4998b2492df025c32b864f01761ab400883bb11762bea476c0970cae193c05d86ad00220eec57d849911751a6e637836b0a6e14e47a38d2281770c1c32785cb1e9202ec476869b0e4a33da34dc0110d5202ec64a864f0266025c32b848f092e1a6c921882b02a22da2476c0bb00221aa4452cc9502ba20ae11f826a81770c1c05d438d85420d1c54640bb8176025c41589cc84d731bc29b8c57195a2d8c4b78c08817720ac2e5864f00223d2404b81fd026602ec1db80d10a321124501826a817720ac04b91550b96193c0088f490d5231a41a38b6504da281405d826b16fe0e3205dc91f00221aa4637836b18d600c429c853b09f6123c8a5913f01762d3c0879067170509b62e985dd22a209b2415c27d012d1a1e62b8b9d05823022309cbf1169e2e72296c6650a6e0b5c5748fb303c622943108d2484d713ac1c6882b02bd025e00886570ba6172c327809716e618cc3568c9504d614b41db9175048914b6296826b0bba172c04b86570c9e2dcc3568c9504863d2433286130d863fbc3438ca316be462c78b8bd28d0f31bc56b8c51079e3132309cc9502a20912296c0970cae193c5b986ad192a0574122426b812e195c3278b730d5a004463780310a7214ec27d848f229631ec89f8c6917d22fc448f8bfd021e490c5de409784d600445b985cb0ba618cc04b83b7121e059a135cb730022195c32786ad012e0edc2e585d30c66177428c917504d50f86113822b16950e3629e853b09d624cc0af4097812e31bc65183cf087e2e4a04bcb730cae193c35685cb0bba025c135c24709e2091204bcb8b0022195c3278b730d5a))) (q (q (ReplayFast.packedGroup 6 0x1dd42f58907120613ec266850f15860fcc42081c9263a0fd47028efb06da07ac5c444638cf24e6456142dd89d2139416b813d099a118c54984a3100e2024405877516ae2c64526829d1e8a0d042f582dd21aa27fc56193b507e60f044d1887b07ba2c440498603211d0b7652686850e92413457282ef08320bcc16e86b3162a15cc2988dcd207e2c444ff859f198626d407c890489471d8c52642dd8f1a293486c90a713fe30ec588413d85ae139409e85f5099a0b7454783410946443c16144a3951e0d042fa810b053a1fac4cf90ed060e27ec19788891ece16fc4038f7085bb0b5c272813d099a433429482dd05864dfc23d8ae085bb13644fd82dd100e406485c90d3133d0b7608590c7157d04f616b84e5099a04f458987f71e4600cc5108341098d04f616b84e5099a04f42668b130bd20b74019852907de128c33c8a4a827b2c4c3fb8f230066421c09e8a38898f4034516434f8cfe312216bc4e9099a0b5c263834f155e042c3e49356869f17ac30683c31b061fec1a790830f3a3fc431e86850d021dd42e38a2b14ca08144ba8a3707e6210443d836b1a7e297a26cc307136a330c35980f9011d131e05d90ea85af13a42668463219e0d3c08582c308361fec2b182d71431128e30687ff0fee1ed479186271f9209bc22b434f8ff602ec7f8880d069d11ee7f38f81068a196c333909906a5118e231813d8d1e3f9c7c090d1027a194c33381f905060a1484a86ab06162c12231c4e51f024344329865b03f21aac185808f09f24212212c61121050f8629785f10f750b5e14c90ba84ab095416b4271868609c21deca3514f21fac4c543af9a023332003c0070c510e7e0038462871f001c5804085800e0212127c007049d0236003808c84bb001c12e4237800e08da1c2c00710650dd6003899286cb001c95c40ed800e03b21aec007230d038e00380e286b7001c7d04357800e19a21a7c60d277a453a17bc303060a2542122c24505850b7626690cd00662c4c3fb8f23277a292a16cd0e11ee10b5e1a386b285432cfc1c08afe84f70ea4161426d86864aa2135c32f0d8909962fd8634848b29240058a8e804f009c961423f9fb64c72114c34114d907e6329894e83cf120c5b041e383220d5a0e9c553109506a6049855882db0a744f1405980e60162089c11f1acd03c630d81d2817713648099023078618fc865403d807a0d6a057c4e91861026627d879680b301d430340378bee00da008c1e517b9001e008805900c2017400384a502d9016602c86c901760164590800716f5025e05a8364800f063c02c801118de0dac29b85390a7a026404b805f0092012c46c800717ce3f0c5f6891112422f7c0df920d09be2512018c5411241001e04b8031000e004429c80990a6e136c4864007812e026400880af000e112c25140318022025c46c8047008a2ee40b78b7c800f004446c804b18f6011c00380490076016463780311766306c63b8ca1021e07841ae855d070a1b7a04cc0970132044c28981a918de0f545b18099012e004446c85cb0ba6016c0258061081e03c431941a980b2327a057d0bf002223640258049008e016429c8ca1183631dc64b88de8133025c6378047008a02ec1e78b7517c5025e04b81a902da02ec0f185cb0ba618cc04c83b7117604b4829902f015d078e1db8c6f07aa243c5b14097812e06a605d822918dd05b663782d70177328c02cc01100b202ec2838059022742fc00888d900960124023853919362ef47d187ef18f903c602485370a7a43fc34d40bb80b2012c02380110cae198c07888cf10e602ea078c01100b22364025804700c214dc286850f1ab242fc0788bd518da43f4422892e81e342fc00888d90096011c29b853911c2249c49d902918d902be637803117e232b46108d61123e2cbc1d0871f20c1016602c8ca8812f004429b853901e2169a02cc05902da025c0ac815b069a414c11f8bad04d5025e02c816d012e05745d681e31055025e089805920a62f340b68bad012e02bc5d69053170e2f3476a8c7b0b5600442e98155048a0204508820b03524bfa089c05902da2eb44528059068e05b404c80970226316c0af41138ba62eb429b853d21fe05540f3820b22a2044a0b6c0590022174c33285cb02da05641a6905305b22e1c1de8631142232b20b6c05902da078e13e8b0682db025c02c81f902da05740f1882a82db078c8298bcd02d909166298bed1886301c5cd8bcf123e2cbc0f286e883f3016404b81e3114a0d1c2e985cb0c62079c86b8b0683cf32b40088c6f06d6199429b85391e8e0b743438a0883c7004479491fd14dd05b600885d30b960a82057cbf904d5026606883b71285016604c81590132025c0088c6f06d617742e5853d02ba091c02c920f00ea0eec871824480b30d6404b809902ba054c0b680591daa2e9445485dd0b96091c63780310a6e325489f80af15d2449c0f183e103ce187413d901d0e6e04747fa8bc90eda2d720f3c0970815016602c85cb0bba091c29b8c9515d22f941f085cb0ba618d48fe8b17135103c67928da0815f17742e5824318de0dac29b89d8813302bc04b80110cae174c33186650cba172c3278099029e056c078874311ee353c31b41c3822e1ba2078c5dd0b96056c12380110a6e14e42d382450cca14dc29e81f9038502661ac81e7015e025c008826509e2) (ReplayFast.packedGroup 6 0x78473c825b07a639d212dc0891bca02a412d885b1ced096e0448de5029635340f0843b1cf107860448c3c80cb04747604023928e008c73a8065076e0ec47cc4065804639d40678123008e01dc032923b08c239ea032c065128e3e62032c123209e0dc2011c1e1128e35340bf87af1cce39b40cf8dc310ca43d473d84611cee1c1c3b384691ce60e6422580a9022e122c27e8e790086011c09181030046006c5c287030df2062c0ad8cc7016e01f404a86e907a208740328e7083c3067c6e181230206006c737818b02f2029c685419f8246410a074c24115ea2cec25840a9831e3794044c17f01d22a644cd92891cea022473c842f07a6331a044c0e91b1605fc54c899b1cf6054c6a68c731cda12ec1e68411251239d41488089015200fc0cf84c31cfa18e40f08bfd0de213ec3818831055e0b0470d84c70c5e096c8f744c787fe4332261c0e91b1605fc54c899b1cf6054c6a680d71cda0f349448e75095639dc7cc857d055e0b0470d9163004a4a1a255c1330a1a1aa494e41e183c2126612f8e4c885f03a40bf808113350f360bf80e9153210441e68e6702fe03a454c899b0822362c73d92891cea0a4404480a9008a00fc0cf8081133a331c73c8153097635342618e6d176e1c0c8b386f11c3618b40f6819d1cfa4a1c52a4411805a00ac6a68151198d0f360748d8b1cf605fc4cd8a99011202a40cf92891cea0a4401f8c7317fa0c8612f862c85230e8c1cb839d1cee39cc738822388ba428a074ce7b01d205fc84a8358820f120c12440eb8a1e0ec493c40e981ce370c0b58d0b02fe037c6a680eb01d2006c01182231cee011c61b80a700de01ac0628e750a06041c235843b1cf23e64014837316b229ba111c76f1cf502a605480a6833f043c08a8d8b128e3532032c223033e019465f422383be07b46d691e71cc501ee53e8a7714fa01ea0f1c50d005104be2048290824b1fec3cd878515020b04223400d891e1a3c00686610ca242d435981250c72101c204872a824b0494247800d0d6607f434786610ca242d4185802912a21262092c48f001a1acc1a6848f001a1acc09786391556101c2048517115e3e34092400d8b4600342d28189001a123c0f180290a55078e006848f03c500362d185a50ae624f42478411008e011400c801300b6017421782c5079a088c28b850f000e155425584e106462eac190800c8447123c0c7852b099a24f42b982c5008e1a3c0258473082e164c263833b04463d3c3ce8ff116ae20347fd8dcd1241088e47788f304463fea263c48f031e0b14023868f009611cc333805d00b601142d185a50c46422c00644ab926a207448444a3808e208224cc6b3069a14aa246cf7d033a3ed49a0447b9a120ba467a434f81fe0d3a237c13510410d761ae8fc688c705ac6e4445b8052149222bcad518fd0ade22b82b706660cbc4bc44579526268c19689fe885f011c4594427831e0e2a0fdcc6103f6055c12043758d1e0dd216ccb6705b110962f5931c826f04ec20d8136843f04d410f43f5928e20821dec341065e0efc18a87f71e95065620d8194875f254445d86368723124c24a8cd686db1e2c22a431b869a2a32135c8092229072612a80290922123428c80d30c7615cc28c90210bca1fa418d84e508f213341c883bd153e072420d826b06d90e4633c839084ab00a428680d3158a419c1d740f18c72493c1ac40d384aa04f40698499092e03c216ec419204a1a7c3c585bd1f9d03c648290d081a7139412a813d091e14340699067099a333409a87ad16261fdc7918033210e28e2069c2550ce6042c09e848f20ce143406985451b2e03fc7518a83065e27ba069c4cd04aa04f424784e50a32125c24c80d305ba419c286890501e21d5c1fa825f14c211ba1fac61b102a4b9a16ec67305ba042a069c90521da083439583f501a50b7634482dc87eb24145a890ed0d461a9c18489b10482091c2e68603070a0704317815e85bb0b7425587eb133d0b761588425151d09560148499092e146445d88150c7506ce2fd9020805304f401484e509d213340d98a4d08360c6c9bb8a2a836713a409e802903660c6c3428d8321ed06ce27484e5027a00a40d9831b0c9906ce09e81b3027a00a427284e904aa29343fd87a1089e0b7418d8a2a85bb27449da82dd12e9095609e802909d2133412a831b08360fd43cf89e087eb106c14c90bb0ff5095609e802909ca13a44ff831b1526239c16e89a2836713640d9892a8053095409e802905bb17fc1478619041a1a742999119048500a601484e5099a0b741fa9369153d0fd620d836d04d61f9c5b6436d88364da41de915714510b762fa81c90cf21afc3fb8f2321e244541a08a2084d73c642b186410d0a14ec4b941c99522292c3f589a0805304f427284cd04aa00a43f281c903c61fa20e4c6dd0c320a1c9228d3904d607242b981e30c7109ae1a0853a8393081c1358958805304f401481e30a5100a609e82550a1e18644a087e9050e18e42b9859308ae207401486850d022962014c029103a420c1038611184d0496208868f26c6072409286b308b636dc0034255863604f20d9c307136a330c0d9891283c7078c204840704aa1daa16bc66d0b1e180c21741c9884e0eac937904f26c504f627484e505ae04f458c82dd1636193427484e508c6202c3068a4d10fe2b9423d87b50efa)) (q (ReplayFast.packedGroup 6 0x34162804b007223c4471894506760fec40587c10032018419385730c7213e4272809d06e21802162c04b00720cec1fd880d0dce201c80c82c5001a13e4006804b00720cec1fd88072032006403084e506e2154427083f71de623748208920813b016c009828f01390b1619086bd075e0cec1fb84f7009600e400c8061058a0dc423c8551079a3cfc46343fb8da2403446543cd88ea24421d7c4eb05590e56024804527490e3600a801319490e1e02580470cb632421aec91b009600e44a286d110161dd400c806106e2154449a8a1711ad0c8626682ac862722fc4aa800b11390c461a0900c85ff1a344c342d98c1e205a167c16310fa059a165caaf14320cb44dd42bf8c1e0f041f983e884b7137c79e87ff0fee20043be8f230dce1f5a107c20f0d3a1864040819d8bfe0a04189819d048508ee4ab833113a106260c48a1b06221b3a0a3c18914360c440a381b10715051e0c48a1b047628340a389df13d2185411986e113fa08142738b1d12c108ee0c48f771435078620d83c3214106260a389df0682062416181dba13e45220c4c3110bbe076c80289fd03c213b44f486b9062221ac2b9823b14260e1c30b8597075e062424881c90a4908ee30a814713be0d042988ffb10161f049e3877f12c2071c14783650c321fa478e831283c327a44f8814713be0d047a888090e92202c3da877d0bea078416183f30b0a195441e857306f2284c94d8d9d139d07860a389df06823d444038f45200a27f435c81e10a5e14c43228a0d14260cc430b858d041625820f0c14713be0d047a888090e92202c30a93c712c20a3c1b286190fd23c744e78d9d0625076e0ed82c30bd20e2c0a389df062218341a09149006e202c4b0877504fa0834123809313d2137c7ad41db8716051c4ef83112042177c1dc81db12c20cc41df87f709be42420edc287164d06ae19d8b5483531e744058ba9095904561a08f232291043e08d80b9135503760f481ed0c4902a620d868505320b62044c35d08ce419a03dc57308f2448a002cd0f01123414002814d01ba3434023834902f500160448d05196200140ac8d2b021e0f5468d400599d2043c65880891a0a03746868005055e01ec115834d004500160238cf5009234240548d07000a1cc203dcd1b008e33d465888310e061be403d91c110d102a61168b42800b346c0238cf50112341406e8d0d002e017c030853f000a341c0de843f087a34ac69392510d522012044c01700be05fc08a80891a0e06f439881a919621c946748167021e346c06e8d0d00ba01841e8843d1a42349c0548519100a12920d4c04719ea06a40f08ce88353011c0bf810f1a36208421f81551a55043e00c806106e102260238cf5021e012c68e80491a12017402f802f03b606a468d81ab047633a45a18089043a1c0c43a882f1a4108ee0238cf503c3054417f41ab8092342408a804719ea32c41168b430e4a33a20d4c0491a12076c017804719ea043c0258d1d0a9e0e540d48cb1196a08b43758b4307aa3fd46748d2b2426054c67e41a98352078467441a9809234240238cf500ba016c02f8061047504560248d09008e33d402e805b00be01840d48ce9022a32d405c80230356341c11dcb43043a280a0d5c01304750456157804719ea06a467488310e061be437f802d021e05fc06e8d0d009634740248d0900ba016c00c805f00c2153c4388d2f0356341c165825b0dd6458c68d811521f602a46908a0307a232c208ac0491a12077401180dd1a1a012c68e801700be06fc87f821d196201ec08a92970d52349a12dc04b1a3a00641ca91631a3506ae157804719ea06a467488310e061c8c016810f009634740248d0900ba017c2a781db032e40e40d5882f0de232c429f8d21072a49fc68d41a9855e011c67a810f01ba34340258d1d0092342400c8061059e341c0d481e1196208b439d839506e2346a0f0c04702fe33120d4c17f196a054425140dd8092011c67a847b057e0c8406e81e119d103760238cf501ba055c0a882ff1a090376658802b057e012c68e801901ba06a41c6839b072a34bc68d91632362341c29f825a871b0c84024804708f634240ef8cf50222153c39640dd86420afc024804708f633d4088814b19fa0374080870f0eaa3e3c1c64321879a0c8467443cd855e1c921c6c17700460d2c68a42ff82d233f215fc04719ea012c68e805d00c2112c2268d271a5a0afc17f4321857a343a17fc04719ea012c68e844d1a4e112c024847b1a12077c088805d00c20c843a984a10d260bfa190c04b1a3a34841cb8049008e11ec4088cf51a5a11346938d0903be04442a7882f0de2341428a888307f621da15fc5130939096e0248d0903b6011c67a811108f6096c6748725055e48ac38f874f05f9096e15f81e18e16168208ac1d9022a07746868023077203441c641158732341408a81a90056153c0ef86eb0e3e10f468d91531a0e0afc915853f236902a621e843f1a4e34ac09986a90a324a72044c2c11061001611682c10009008e05480891bca008c0f08aad018239ec045825b02b20a4693384f484b735340448de5004607846c58dc302ee39bc1a48e6701ba39b415e829104b64612148c0891bca008c0f08aad1b16370c0bb8e6f0692399c174849884b702246f2802303c22ab46c58dc302ee39bc1a4832083c302246f2814d198e) (ReplayFast.packedGroup 6 0x90c30281b11522087c0ce84cf0c1a0f0c3e581a906e62a8a0d8c24303121c440d8850914dd06c6537819d043a0d048a4880b0f6a240447e860d07fe136c8d584310346097489b41898c0a067412184e71122194433586710362087c1c383ff0bce18740c4836f09b6182c22082b1150a29e4205867505da15cc1af88e883130ffc2f381890c1a18741a086d91016201c5ab87b51e8a189c1378361099204d4839820326910d86205836105d90e1e306821d154624a449683410db2202c40687b50dce136c1ff91ab08621414285825d874e07ac24281830e5d090e0ce860503ce087a0cec605033a087e02781b114dd082e10583b925a1067610f86050d6e0a3c88e886d0c3208342ef90210486214c12e819c843f013c16184fb04e6087c085800b05c21d148b582f513b90b865d78abe843f013c161821f0e5213ec139827f154219c488e421f899e106c02782c30cf219dc085857b052e0b8410f905081c7038c07d42d78d1a0b5a14ac71d0a5500de1a080368527064431c852b052a0a4c022437389a20f0c1ff83d683c705246d74005800a078a1aec00508b50c9e0028456839300140e44319800a0e4217bc00505ed00a60028028827b001409e4255800a0952069c00501a50c4e0028d1285ff00142e0406d800a01b2162c00508290ab60028564851b00143e94191800a0642140c00515a909c600286e284c3001441d424b800a197a113c0051f3d086e00287f88433001431d41e1800a08620e7c00514cd06fe0028a14836700144a94149800a254204ec0052471023e002824a80ef001425c4061800a24ca02fc005011d01760028f1e809700144824049800a0a32023c0050f6d011600287568077001445e4019800a1eca00bc005116d0056002807680271cac002c017002a001400c8013129a22fc02f834111ae211c18982050139006600280451b2a012a009c005002e063c0248045008e004c1ca82630c4622e413e8135068220fc18c844f101e00ea009c00500261a0c00b818f0676006445c889301fe002c14e82c305fe24ec7fd8809100e1d247a282ef215a0bcc876883e80330cec0098049008a017c143861904ce080c55585730076202c40387c11e8a0174193814900c20ac447a80190a5e22c20a4c837103e0bfc0d94061867635ec01d405d9142209c85688768077004c34186d6800b001430e803a80b7183466a404b802e063c0228047068a016c13888928027005c0c78045008e33fc00b8013031e0114023805b114611bc025405b80261efc27c404b800a016c030840f00260d0400a88e300be1d6441440158096005a009c0470026011400b818f19fd004e009818f002d004e00b805d000a0054009851309da0e1c7c0814883672094005884280bf083414086191815017602284a28097063c02e40198096012400c403b80b6018420740318be2078200cc58d1261005e0e780058062001402f818f002a004c00b80190076233202fc031000a06cc02f8045008e0ab40bd90cd071906ce01880050676017c48a82ad219a22e40d984e70a1223ea0d9c4cd129a224c07bc68521e5017e02580150026005c00c80450ac22332002c1b3055a0114002804b008e06fc0a7817b18320d2458f821b00be03dc174832084370ffc46241bf808a011c67f8a8d10420d141c641b3808e01140c788952292201c80c805d0076427446b405d80ba016c00a84e9039a2c74456403180620e5207bc045000a012c02391111b4502760258039128a14c400688e311ea202c7a8405f808a001402580491cb20f9472e403b808a012c2af8005008e26cc0b783e51b4500c604e833b007600c44689129100e09849d784e70ff6230a018c5fd22163ddc030801906e6005402e80fb008a0014025803107ca160c76c843d087e3bbc2bf8ef28063017c00c806106e61cc476f80311c81017e022800500ba012c02f80610c2e11fc18684a106420d7477d403180963bac02280050092017c03085ad1e060f34018403b813a0114002833b0092011c162900d1016202440387a30366086c113803b01ee0f946d48e5d05d2227207bc04b0092011c659889c807719e480c8b57008a001419d804b0092011c02f8061037e03dc2b985ad0d2e185c23f835d07ca0e8c72c8cb303be204401d435d809601240238eeb1b523974226887881ef012c0248047147a24c407b89210ad200ec6d48e5d05d2222a01dc045000a012c024803b008e02c41f28da31cb232cc08884b4837f1f0402280050096012402f80610ab616b41d7835d079a3bac1f187e90d82012c024801700be17d40df8207264a088449b43cd87ca157472e435d86ba45021d7c5770ace0d761f28f02844f02740d9833b201a201c80c805d00b6006402f806112aa24bc1fb84cd204217fc1b98a030c01086e19d900d100e40644058b570c2a0114002804b00920c841ae8955125e40c410d893f1262185c2b992d1068e3fb442182270045086e02f80610ab616b410d435d8d3215cc10d41018e121c9c8b9810086433a541f28e90858b0cec46888d72252202c404880716ae1e8c80c82c50366231a162c679009601241fb82c50ae615dc49888ca858b17bc34b84390a85027619d804b0092011401c809d0ac23bd473083fb119615744058d5316ae16746e688c6813b0b1404e91d306b9027616288f111ae)))) (q (q (q (ReplayFast.packedGroup 6 0x3a9202bc03b09f6043c93c83b126d9010e01e84fb010233445a28eb306be034201ec03b1d6e010c757810f1ab610ec75d80051b26015c6f68aa702e23a9412b8023007a0dcc014827280af00ec75b810f1ab610ec75d83d700863abc01d8eb7021e356c21d8ebb26da00146c98ebd0a2209cc1b98177010e0d2475240438076043c1af936c8077006401d8ded04f213ec0028d93021e356c086802d007e2a9c0b88ea504ae008c01e8bfd007637b40028d9302d2372408e8eb31d7a0e5c1ce8eaf04463ab201ec1dd081d00ee0c78019823e00146c9810f003237b4553816902e2372475e8ea500763dac05f845d02ce3abc12b80231bda3acc0028d93021e356c086802d007e02e406a882f1d7e1c0c38684ab056620c201dc0051b2637b4553816920fe372200cc131023e3acc0878d5b00863aec21f8ead07663af400c80bd009639b200cc10f1ab6010c75d843f1d5a0ecc23e844b0262129408f8eb3000a364c06b810d005a0eb47578397007616845e3870d0032021a01dc11f1d660eb47578397021e356c0218ebb087e3ab41d9847d089604c41c884a5000a364c02b83cd029a334401d8e3107ee0f8a01dc397076600146c9810f1ab60434016803f0076008c01e8ea505ce035474186a91d7d00f61d98349000a364c0878d5b021a3a0c0438411007a343a02bc131021e00146c98dc902ca05d4063809d0026015c68784111d05010e08f8eb3000a364c0878d5b021a00b401f814f02b63724668817502ee02dc75e8d0f1d4a0eb41a583491d5e008c741839703d21bc4021870d089610442d04019800a364c0878d5b021a00b401f80190d52008c75f80bd074a35c208fc3b7023e372400282371b25047e8e0811da5120472087c10f06ee043c08f8eb3019e00146c9813502ea3af4687851702b2022c148411f821e056475d811f07a6334212fc01b01f502e612b825f0172008a1d7c15918490dde0a58dc8846f05d41fd41f1829a372208fc157021d04760028aa6821f00146c98ded021e00140a98ebb02a23344553928907a63aca087c1691b9103ae13c8dec8173077472940579d4a0d4475781fd04c2289c0f8803b23ca3a0c75f8e53205a0b944e540059d7a1dbc002404387a21f8c7564005800a3164021805719a202ac05b80b51a1e3acc7368517049d015e002815b02ae356c75b843b1d75010e75b8005008633440ab800502b63aec21d8d5a8087010c75784692486428c9b6404381d6372401580b91d063adc08f800500860e64087888f0de2015c37b87030e7a484410e89471ab64db421d923526623aec71882af0a22454c1bb91e704e63afc29f8e530aba1622087c0b91d06001409181e903da021c7368ebf01a2017c75940b9800a0d2475280b91a1e03ac0bc8dc881d7067c00240d187a23ab205cc005248e006c84a4005800a3f8c00292431bda37240b5938f1a1d021e74181e501a100166f6827908c211a42358eb71d5e010c1cc89471ab600b41d78e83000a334405c810f087639b475d8e831ab600b40218eb71bda4db46ea8a6f027a143c30e815f1d66420468783e5080a021c068c2371c6102e675b8399008637b408e84fb1ffa03446f68eb709fe3aec7fe80b901d64db2068ce831ab600b48bc80d11d7e4e0c0f680570e7a4db49ae88eb0a7e18742c54005875e251c2308eb71bda11ac00284ff01023aec687815508c500166ad8eb708763aec9b68dd5000a29ba1d7c3af212e37221d7d103128e248a13cc0b3015a439466840b99a1e37b4741802302d62a9c75e8dc901ce48c475b802b0a9e07a46f6811b0172410c084807300d63abc1cc83af04f213ec2098ffc87fb04f429242b39d060acc6c9803f005a37b408d8c5502e22a9c75282572512008c75980b903d210442d080d50cfa30041fe87c688230ba4207c25f1ca508de7418c5903be07a40f68e531cda08dc75f43fba4f2343a1fbcebb0266069428a8019094a05347a6824100ce138426d89ac87c7356c0d28e83205a459c5a043ad875a145422e847c87af053c6e443cd87ca3be468743af80860e64087403b83ee00ea1d3c3b70a3e11f21cac68d0d2212821c8c7a709390e36065801480bb07fc02e4387876e457a1b9c10d005a00fc1cc8792849f093c20543198d1e050418383190d5d0d863ff8b12847f17ac11f909c85db32e4658816f1975036e06d80d909650b8614d832f0e7d0a9e0d384d511f2219c3dc81350eee1e24679428982c23ecc21041ab834a324a048c04f054e06ac8678f7701220a247c0829705c227144fb83431ca90b8627d8273097a0bd452342898cf20d82048c09106c206ac306804f01221b4c4058b57219e051c7bb8b0f009e062447c89a08123013c86781ab0d0a292c0278f77099e106c306814701221f2c52e41ab85120b820cac679090619dc0ca82f302fe06ac1a942e185da013c161867905c20d866aa82971f010b86176804f05c20b0a176c04f054f30a453742898d96194c7c04265a76a0d046a0425d8b3a0992121c511000903b69c880ed02c1087e5488a7904662a8a051c0a3054d086680784dd2261080e18c8493092a1aa40098e6b043106c630f8787088d06267ca81b1163a062430287ed0ca644720d8cb1d03123ddc0d8888d1e62458464c814f051106c61a2818883534c240b1419d9d8a16ca0c4c04f0312) (ReplayFast.packedGroup 6 0x8143ed845106722622018c00f1eee00440c4804f1522260c5518031071613a40c782a724d900c602780111eee2a8c0c489830bf20dbc0078a9109aa0f0c35e8a81034e007c0a38337044208b48ec876522560b0c380877107fe06c4808803101b603d2007c011009e003c53c817f001f139c85585cf009e317c00781990716102c32180d189b63bfa007c04f18be0b0c30784e724da3ddc008800f15462a14297841901a228a2007c4e71eee0624007852f18aa1f6c103400f89ce49b414d83c1009e317c161860f2156173c7908651099204d42f28189001e26540e0c68323e9003e3ed800e82ff013c0c4898b09ce1f6c00f40699eee013c0348ac10f962b3a034c04f09b63ddc66780691a522682034c2050c1e3ddc0278791161e322c034417b98be013c8ec814702f606247bb817f1582262c2198ace82ff3ddc0c4804f23b2051c0bf8b0f042e26820bfc1891eee013c8ec8147046605f4103417b8122013c7bb821e82f305fc52f817902f50686198801e82ff05fc52d91d314ba05ec0bf8a5b18be4ebc52384cd032905ee527817f02f6296a0bfc1dd038228941a081a113920624103867b02fd07760d081411482293c0278a5d175e28c20e0c0110343068452f417f809e29720bec32d003d05ee0bd8a470fbe297c7f48a3082f705ec62f8a5e82f705f40bf817b040e04d414f8a248343068405d8a46834318340bf817b040e00dc512417f82f628941a08179149e05fc0ed810a82ff063c2ff828f06b20a2c64988e5041e0c140e0417d82f2293c272818f02c60584040894709c20c8a0bdc1790366293a0bcc25b146105c600a82271b6505a607c801482cb0c14181801482934b6c3f0413783d60774731412381ba1aca08fc5c91afd0476040826281d3083412385cd01d1043e7da826881f71a347be40eb82564c42072c4e109aa193206fc13d0a5503760c880b90812101c00940d9899a0a1c0c88359019b0644006830b061203340a4924f017103463428b471ee1033618581490525031e9448cfe817b23c400684790a32146c06984e5017a031c143897e817b106423c828712fe18e42b98593017a1e3c1688ad0818f2b9413f8af2817b2c5413f8b32817300a429540b5817a02d466f40b78a32147409e40ab8a5e0a6c20c86ed05c1026621483688117032c12540878a1e093a018c4d5006101be1a0813680c70d1c18d405f83de123202cc06f00b1010e021835080bb0974619405788f63432021c00506a500f601e86bd00ba0ccc1978964807b25d4515832d13a100161a680630022001402b8159033500463a28090800b018c7bb808720b6010c002803d031e0d341a58cf109b600440ac814b19f1004602f89bf06824f34008405f80be053c67d82bd0582389a043c18900c709f40318087219e001401e818f069a022c01e818f138e0a1c7f387bf021604d44e284d30f59022e199896d1fce1efc0a5814f12d6134c02f408780c600f40c7834d02fe295c7c08fe70f7e021c09a8a4d013229aa031c043000a00f40c780cd069a0d2c0bf826f00c60abc0a08283050e09f4085818700960e4c0458e851b3200fc08880ab016e225c52b89750c1a45242f6880b0f6a189c06e84030e5902de198809d12d902ae5118a2b013b369c8a4408b9b720d04515860d0432137453a8a1f1fba28a42b983132245018e0218005007a063c066834b030e018c0ac814b04fa307404e817b1d9e372c04580e5056e04ec3c04063807a00141a6834b04fa02747428d5f057a017611d89be8087010c1a6885c808709f40cf800500ba010c01e834d0696018c04ec3411b06259419989be80c73ecc008cdcb1d0a357c00880d9057a46148f381df1cad017e6b782bd1d35010e1a5804280bb0d3401e805d00ae3ddc0c7818920b6017c0a784e709ea018a008cd5f1d0a38dc0088dca80c737646b98e9d0022391202fc0cd0312067c7e2890b02c9017609180df02b2066c07d4057944e015a01ec03d128e052c1a6834b00ba094c0bd405d85d630e202bcf771f2a1662021c19f008500f602b818700960a0c1a18063019a0d341a580051d0a045c15e805d00be051c42e8d99007a2edc0d087050b221d5476981ed0601017e7428c670b3e19b401d8089076616dc01e848d0aad01761a1834d06963a14002827d00ae018c0bf8ce31c6e1b5488a874f101a1bfc3898865176e05f202bc18700960a0c1a1834d0696017402b83b304e2027202ec187068603341a5805f00ba02767648ec307a2334c0ad83cf1d9d021e0fc86530cb60984356406380c6021c1a682e51aad018e6a5834b1abe018c0cf8d3302f2094c67440878696357a031c34b1abe34c41a68d1e807b00f46cc40579d0a3b2c34a8ed280870c941558fc4807b0ba472b403b8b3e1aca00fc01f01d6001600f80051b2600ec68780ab02ea07c4668403b9df23af4040801f021e31646688165016e02d42888eb3049e39b200fc03b007a010c6d88ffd003e343c0028d9302ea0f5a021c03d09f63af41f7803b1d6e043c6ad936d087610f41d884a91d76103403180cf1eee0b6c0af401f807a13ec01d8eb7003e0e4c1d192791d65007e01e803b00863abc02b8eb31ffa00ec75b80051b2611349238081003e33440688371000a364c0878d5b01ae0434016803f076a3afc06a8e6d069a095c129808718e2)) (q (ReplayFast.packedGroup 6 0x2c2c1d9914500ea19cc01f407983e60aa47f38ef9021d00fe1d78ec91da6357c01f80d480eb1bd40bb8cdd01de1dec1ab40678316019c098807900ea0c2425240798626178a033c2e70262001431c8349060e0c0c86780230252030400a85b7076623a4193813719ce04746499151014e019c03c810d238e300a08ecce70426047412390e3003a491a193c3b3161625747be884902b21802094c30302620014173834904c6062c2db88e902522572173c2010316101a147c3d714dd08362f086b481bb1aa406e41b782820a1c6a38cc302620e4419341b38c2a1fc20d0c17d059d04be69385031a410446005803c819f14bc067407b95ba01ec37940f583be0442079c5ff051e083430c80f319261a7409780f5270d02be0d98a8505ce06840d98a8505ce02bc1de8146836706cc1c682e683672adc1c582e703663fa457140af932a02bc0db43c586de107c1ec81a526b106de16182e7156e0dfc11f931515e102be4ca828f036e02bc1c582f718c502be0db899505ce02bc5788f3d078a1ffa1c6c25b156d06de4ca828f0bfe0b9c7738637036e06ec6ae8ab704b629bc21380b8815f0a3c85e81bb015e3684182838c82ef15b40bb8c408657425c1959094875f3a148e88d9883930a1c0c7902105ee0d620a5c18f039104a607180430252124c00941299aa20eba071c18f093605640a5812900860c1c35186a701c61ae43bd841082af13cc208414b829605641a4815709ee103a0abc14b02ae0d2400284f30046007c74e8dd919ca08ac03e847688230ddc786440f898a126c66c847c8197032c1db8012871b3f441208ee7051614d41dc838c881b063c05c4407877604cc00a40e584760a741294027803a0084013400f801e039201ec00f007909ee007827a8597003c1654405801e213a201c00f09110fee007864c8753003c1d442a1801e0a821fbc00f1b050f96007859a87c7003c53f43d7801e12fa11cc00f04710f460078d44879b003c9c543c3801e30721d8c00f19dd0eb600789da8743003c8264397801e1fca1bbc00f16f50dce00786a486e3003c401436b801e412a1b4c00f11a90d7e0078b2286a7003c4694351801e226a1a6c00f14c90d2e0078a2a8673003c5264325801e290a191c00f14f50c6e0078ab88623003c4f542fb801e2ce2175c00f13790ba60078ada85cf003c57f42e5801e2ac216fc00f16590b6e0078b0885b3003c48c42d1801e245a160c00f150d0ade00789e08567003c58d42ab801e2a4a153c00f14310a7e0078a56852b003c5034293801e2ca2148c00f146d09fe0078a9c84f3003c5754271801e2cfa134c00f14d509860078aca84bb003c57e4253801e29a2127c00f166d092e0078ad88477003c5574237801e2b0a119c00f1631089e0078b3c8447003c4e84221801e27ca10fc00f13fd08660078962842f003c4d1420f801e265a0fdc00f131907e600789ac83e3003c4c241ef801e26da0f6c00f1375079e0078ad083bb003c50741d5801e2bca0e6c00f154906c60a381b1137e073443f89d2839b003c0a381b113c226fc33c844313aa031c537906d222906c600781470cf2002c53f81b10682110c4ea80c70f06271a0d8c1470016270c0078a7f028e002c4e0909f1f5106a60758166833f4a2477c852a8337003c0cd84e112e9066e007819b12d225d479c89668337003c0cf896d12ea031c0cd896a833f003c0cf896512ea259c8368310833f067c3df896a833f259c0078fe912e9066e7f489668333003c59f8d81056106260ac814b099105f600784ea822300fc0888990819f106443040af830e07ec06740919e82069c2f98205065a0a6c3ae875b16ae1cd43a08f431182191c88082c9074207a466d401186d60592007c00f0021013e74c8e9b0876355a007c4e9039a02bc027800f031e19e429582cf012203241aa833b21ed02462748189033223fa027c189015e013c4f3800f031e0734274852b08f202443ef817d040e2a2c4fb8ddb161905f625e8a8f13f605f44cf40af89d22c740278091033e145c0cd87df015e36940d48167003606c2057c7df09d2067c28b816102c6032c38e80ae833f13a40cd8189031e14941678da5019605840ccc12d015d013e27193af0312013c271819b031e1f640cc84ed027e06c40b388ff1b4a067a0d8d31125be0a520cfcac501bd06667908ae70d9d065629188e903aa0e220b2c16516e237d421d8d34817b02f4014417b8a2205ea0bfc09302cd05ee286813c82cb2dc421c843f1a6d031e27684e51f4e04942728fa7031e13b406386e481c30384707413b9ad23b7c21e8efa824b067c916835c819f0ee4067801480df01bc403410d85862604005897081eb3df42ca858d02ca0b7a06dc0090dbd004607a800f0022084413984db175e043428280db032a19ba06dc00f0022084462f80db0889043600786790f521e943d18f23206644542b982fb021503d6007821103ce003a06dc00f00162ebc51940d5821a0352034c2d9215e1bca018c00b02f1003e02780db0716003c0bd82c2801f187402780db07160ffc02782c301b60e2c018800f0312102c03440db806213a4936829b009e003c7bb818901b6081c58782050fb604ec3b040db89d249b40c787df001e3ddc0c4804f06de036c4d084d504fe049423c8ea726ba037a06dc36f006213a4936829b031e) (ReplayFast.packedGroup 6 0x44c015828704fa0964126801b000207dc1a381c5068a153c128802d0082382472f816b03be374c78490431fc611a4235807308963bbc68c83ed0b5e3c2c1cd80da8083007c15e802d128e044c2a7885f008201340ef8dbf1cc2398c7f1846b0a92152c046404d857a0134243848108590136016810717f9010601680590a9a37ea00dc947015a02c46b68e052452006c4e68103016e0ae2015c001000e07dc027801f068e00146828b8104fa0d144a381c519d20af40208d27005635b404189ae8083049c04488550cda06c2017c021253100ae016854f10be34bc2a688da800f09f40178005009e1ff400f8347050a0a1c1a2825104ae35b4020804d00a62fbc0038cbb1bc63414085803d033600ac0ef82af044a0bf407a874d0df60404052837b0ef1014e6b687fd02de32c402b8d09005600f40ef82af05fa107407a874d09f61c9c0808f8903a20df468e404d9ada153c3fe8d851972362401581df19fe013494084fb0a2606146d58719111e3e946d1404d80562ff427d840a8083001401782571ada153c1288285009e1ff400081f7068e01046c28cf5197236246d4802b03be01345fe83f1070501361c983a3074a0e7400a8dab110e367c096854d08550106002802f04ae35b42a78251068a0a1c142804f0ffa00040fb801f068e01040038cbb1bc63414702810b007a00ac37e81df055e2edc3968d3d072605a2020c54f02de32c402b8d091a4200ac085803d03be0abc3968401083900be064800504ae2e544104001809e007c1a380050082377c15d81e500e234f400080791b0a035c8c2800784a231e2000c00500820d1c027827d00b6014c02a800119760324026801f1bbe0aec0178bf31c1201641d183991c0a37fc91b8075000e3e9203cc05b0726049c025407180e200140208347009e016c0298055000232ec0a88257104101c60028041068e013c02d805300aa000465d80c9009a0e4c00f8ddf057600bc9218121002a07fc7088059073611946ff40019bbe079400f82bb045a00043a782fd0602002c03c405b800a01041a3805b05aa0c5c038894718f101c602d8041000a007c1a382d51bbe0c5c6f1804f03ca0aec03882fd128e1ff2038c1970c561d3202dc04f003e00140208ddf057609f41a3833b04de016c10c895700f21a141878111011e0a1c4af85e90af215cc3598347000a0a1414182510626419c63c405b809e00140208ddf003e0aec13e8347045e016c1a282230d0a0cec1378287056e0b2c12883e30af231e42b986b30ede383a02dc05b003e0cc400280411bbe08bc13e82571a0a02c41a2826f007a0a1c3b4860d17c209b202dc01f066200140208ddf045a32ec117804f05760794017827d068e0cec1378345007a2134342805b050e1da4128857918f215cc4a389a500b1016e0aa815d1b76070c69e404184fa0104043808500e20d1412b804f068e0cec002826f050e0a0c128805a80e30944038408581660d1c16a80870082013c00f800504ae025c025894702a20e4c04240b3868e4e4a042c54f03ca00bc08d86eb00020bb202dc54f03ca007c15d802f023600f434280850e661bbc124876502220cd415b89dd045e443c280805a810b153c09a80851cc233b43b780e71cbe04241cc8e58810b007c01e86850576046c17180b3030a44544038f45010a072c18e895f0b7202d2042c01f057602144ee822f016b100402d40b383ca0aec38b87190e3e1d449158301233204443b482ca80e3021c027801f008209f419d8005050e0d1412b854f012e36fc410894702be058426680b30726012c093813d078645d403882b48167079415d802f02361bbc124873b0eca0444117910f066d025e12b8347000a0fd416a407182d601c2043c257000a35b413e89af015a020e14392290036020c4108947020605843668d2c80031c7c7fa82bb045a000404a4041809e007c1a382511c2601041438257010e341c0b780b31b0e01cc09081271a92025c721802d057a039c7f1885f1c8a391c23581091a320fb47bc4097812e341a059c16f1b0e410c04bc16b1b79023e1d68146810f02b412b8d06810b007c01782bb03ca0cd43b287510e421bbc18081af227a0e4c34985810a7e16c418b8e6280f3007c6ef82bb066a1d94390913d062e378a027c347000a37a40428e9d04ae34340b58dc5224a0d1c03c8ccb02aa05440274079868e311c0028de900f213ec0428e9d0ede07d474c84ff1d36021c686816b18b6371203cc347000a01e4042c2570f7901e61a380051bd202cc03c81850e2a1bec12b82871a1a02940b58dc51d3a039c82181090e3a0c8203cccbd128e319203ac5e10bb217440424071825e3412033c57506bd017e8a49129058501666f48e0910be384200cc27f067e0a7a001ccc100b2063c01f800302b601c404786591aee055a001c18f003200140118cc10d260164071803f074e11f41c983bb0766358c0018e951d3e371466581eb0c42025a001c023016a07a402f82bd022e0c043a787530dfe1bc40018c8880bf008c6998abb012e32da02cc14f031e05341d38ca6807f063c42d806709360c1c00c8131000a008c03380e305ce0d24179805904c6339c0608309002a05241d98d63023a00fc64983430079016603390f50d461a9c09880050046038c173863906920bcc0f98079031600542db805900be))) (q (q (ReplayFast.packedGroup 6 0x3a414190cf042a178c014811322b2059a074cfe7050a433c0a982ff008222d206dc33b01b60d5419d8fe7042a4204088802f01b71efc19d8005219e063c7f3818b029a052407491e7018a13d408240c58686066a053c621004500860c7860d003a036c2b984ed0bd6029c06286830da6202c3da8020818b15cc18d84250faa1f443ca8f231b9a4e649de81d506e2163c05740a7a13a08fc3fb8f232292421c03b8228804304742c2401d831e031c2728021039e007405380c50a4d008667f81cf00423a5c290411f8bd20fe4363406780ce0a4a08ec3ef01ad046e0798058822f0dbc0e641139956010c088c32b00c5043e0008cdc821b138426a82b28217269c804820681cf251c0b080e7272104264a38cc8820f441c12093a3023d040e55d8058820322ac14f40d380961c6a003c0d3000e435207bc4232782473a07ac35b09e5017e30e805e800f06dc00340dd81ba001a079c287000d03c60a5800681df03cc00340e58392001a071c61d1239037e30e83fc80af015c00340db8c3a05ea06cc0d9000d0336066800681af187406f40d58246001a069c319000d032610580068183080c00340bd83c6001a05bcd3b000d00360068006809b013400340b585ee001a059c7e9000d017602e80068163252c00340ad8c3a0f32055c61d121d02a630e8ad2814b064400340a18502001a01cc039000d026634e8006812f0a2c00340958272001a047c365000d02365df80068113154400340879eda001a042c59d000d020e30c800680f317fc00340758bf6001a038c409000d016631c8006801300340044057832202f202ac3c90131014e35c8376809b0a1c0784007800e042a00bc68f0cda010c3578ce100020132003c017000e137433980f6800f001c085807100b1001e00b84e100aa014c085805900ae001c00b807505ba11e40c784f906b901d602389fa80e7063c017405580a6016408580ff00ae005c02a818f04aa00bc8e88d8e80ab042c0548007002e016402a8a8f00a60ccc4cf818f21a501660858057002e001c570805309ae106c2b182c30152011c4f74007800e0162038c87f0585016602b867300b22a0c20c805302161a1488d88090f1a114c161804713ba432401a82b1214e2a8202cc0530216063c02b80590e8e201c8638ab5053a016e34280ff05de0bcc017405980a6042c00582c3008e063c272868500ae406402d80591fc6251c0b0405b802e0b1c4f74059853a106407f8bbb0fb9015e085801721d2015c867810b002e016416184e10686005c2fa910e80b3042c02980c713f60a643428343031e005c24780d3081a2afc1f790c7101620243ba8749005e0bcc18582ef01fa138421085f507820f74988817e805f00bc1ac40578216014c0638343002e091454790e7053a27ec55f832f218e201c2708f6680ab0cbc2da4053802e42743fb8f23222a294a027c30724e606244da4045834e02aa00bc0170466013c11d804505be0be4029833b008a0b7c00b82331fe216ca029c04f0476014c19e825280a7005c0228a96809f011416f80170466013c2d98ff11fce04d42b5404f8686094a022c253008a013c342848f0d1e005c11990d5054e0a64125818f081a18541e390c706860fbc40588090db62d5c3be874907ce0de402982f305de03f40ba8473082e1e62029c04521aa0a9c34786b30d5e43b42b9866d03da3b84127404f8496094c1a1801704661854161867f21050136249828c802f013400b84c1026a0114125861509da0b7c35c810b06863dc440588070eea3d14027823b039605b40f685b904fa136c50b8f5b049e024c57a81ac809f051400bc04d009e433400b404f808a0134125861502163dc44038f4510161dd411d834109da0b7c02781cb02da07b42dc820904fa014c050840b07e2370413b87371fea025426d8f5a80a7202c3be8045009a092c30a84ed106a0b7a027c045009a092c30a810b1ee2203437388090e92202c3be868501ca08ec1a084ed05be20d404f816b02ea0bc40e3804f0bc2175c1e5820d00024b62027c045009a13b416f824b07e2499c266850a809b0114211824b0c2a042c063868506863dc416f880b10121df43a4804d099617842eb840b07e2373c41a8ec7013e05d4000834504ce0394277404d849618540858f7110161df402280c705be05141d482c3027e1fc41bc888508da0dd2022c04504a5012e0678808808f08d40008cae808b011c11d804504d5011e867804704ba0a9c14c834301fe1a2c20c90db044e186c02581c706521d1c3a4903f101216ec8ed404b8d1a1a2c2388571049e0de444c836c808f0d0c12e82c3008e0a9c1a787491012017a023c2c3219e0ea2022c10b04ba0c3c13d824b0e922a6c0e3878d01fe1a2c20c81d7019e1154113824f06f215ba020c30b03fa000400282852116012c02380450ca6196c1dc86aa805f0004021402d87c60ada015c6830649006e2938da5059d0026247813c800f01dc0a290cd03c1000612b802b0a9e00040038251009e007c1a3800504fa251c00d811300122fcc6118b9f193a02b40ef804c8037049c7e38855005d002600081f7068e09f40038947038a14fc143802b04a2013c002801b1a7a352c6b5816b03be34cc6b990431fc611a423580730896359468c839907da16bc6ba855d0d2a00243e18588803700140038947009e) (ReplayFast.packedGroup 6 0x11650e8a1f023e0fe444f817307d615cc1bc88e88067010c26f83bd256e1f5c50e40038002000c021825b077a25da001c5f50002137c157827d01322c4c3ff87750efa000c7ad82bf0126027c083400380023cf43fb8f23077a44540218a1c8003000c019804500020b6c025899906ee1faa025c0990066000416d8045067e0ddc9564019812626e2000cfb9008a1a14187801908360a74000852f208a202411e8260808b0a7c0198a451fd228ba019c001000600cc0258051009e0a7c51d86830089013e000804b00a2069c0198003009e09e405390ac809f0004025805100060814027830f055e0f0c2978419103101460278003061e012c15783c303f2405c0cd404b94de013c0198003061e0004028800700ce018c0cd8dd70096263a033ca6f00a2001c0198003000209e4069829e80c729bc02880070002013c01980030a7e0cc40318a3b0ee61b02031c0030662405a028c04f0066000c00089c713da0a544ad80632159013e02880750066000c18780251b72013c2e48a6f060e0504000853f00da15cc07d8d7925ce069420f806680db00046e6864b00d9013e02784cd00060c3c6dc803300ea00041b781ab0002179c2a38fbb00db1ec4791860d00a5013e019802500a229bc1838859037e013c036407580a2001c537405181320144270800106de01d42e280510002179c0198003213a1fdc79180770682222203bd08713d901d600085e700a242747dd87ff034a1dd41ef809304fa0902028c033000600042978279052a18340e0403ba13a04543fb4033807600cc001830f0d0a0144130800106de1fd44058b570eea44bc13e8099034a4d641ed40519b721384956809880770004537829f0076271c003837f145d00ee001829f065e00cc1878db90f9a0262019c003061e36e41088001006600ec44089c7033602449da403b80060c3c01d80330786405a019c001007617bc001830f1b7229bc34784230a7e14bc0a08007060e086c1ba8859052e4f240cd8685255200cc4058809099a2d5c82284c9086a050c2a1810b0ae6065201dca6f0d1e108c0018001053e07e4102803b000e086c30687cf026a132405684cd07c2098201dc1f905a20b64108800300020a5411890c704c1000e5378043000600ec13f800100fe02644bd403b944609fc00bc4e10065000e000827f13ae001c1bf8a70800329bc00080030076010c6dc8051016e0b5c00b405180a202dc02183c31b724422028c19b008602dc30680371445012604480b101e6021402c84a900ea021c7d585d50cda1a3c04686ad01820e141a4815f02ce068425d80f68077000c0bc803b0092000404c82070fd6010c54a4049800605e45008049000100ee01d8a0100024ab4024c45f099a2a5403b839680070004003800302f24f5401dc0db067e2a52001c03b1b7200ec003860d0152000c183885900a212dc4a4802520560e2422e845927360122054c1b5054a30ba028c03b000e36e400b4049933229140288a8880770c1c00381410d76036c1518017096e25241cf8024802f13842f480331ffe2942001c307037642f40dc82d50b3e03e400a80490f8900061af80a90c9207e414f86850152433c00c83d10716001c7e4827f0c1a202c00080ad04c2496c62e93c6800302a486783d107160c1c0008cc3002e061c0c58003055a1acc4da803b02e102a6054838b00860f42054c0a90c1a02fc021827f0786040205fc2610c0619b414f80a90c1a431c405908f0f6a1dd43018093015a1d2a054c0b714dd029e7b282e081370e8419c4063819e1d6a020c06325f1004e0098040804b000c0124053a3b644cc1924041800600ba012c02f002604cc0128041076e0e1c24e851301b23c32020c013249e046a012c0130266493c947811a8027493c0128133070e004c24d803f0a1a419c08780e0802704cc0128387007e493c35186a700261aec1c780410002304c18f814519ba143407a4013826600941c3803f249e014c286801319ba0004061882c80a7014c13e86a30d4e00940be86b9071e04cc1c3803f249e026a029c6a70d4604cc0128387007e493c0be86b9071e014c04dccdd18b6304a029c5eb02660c247b585b7249e09bc5d8801f15ee0ffc1b3404b80964aa2012c133004a12841d9928f007e493c300805303a6020444389b300c6029a029c13315f2009601f8307004a032c167402581520c1c18486a70d46493c4fa80530026125c05f8ba126aa3a1c01280e90b9a323c94583d3037a026c60140e986c6010c56f40bfa49e00fc5fb83d5079e300c05f8d21191e0e3c0b78c4080a7493c224805307660e1408140a9860e02a4099803f020a09f407440a989f60ffc7b580a901a1004e24b801282072af408140e9808603a2090c66d2245040608081f88017066c00582ea823b106c267819c822709f40834111a1363dba064c0af05d6063413840b386ee05f477f4099810602cc04c80c923e5028602b80a0819b496c0568ec8814b0294050c0cd005d001e0798cc3000e0284001901a8037006c29240fb8d6203ec6bc4027804a009a056c3ff015903a657b801e80870d14020cfe70082010c84b908100c5010602080db1fce176c1aa814d19a6008c00f822b028a053c1b98ece808332ac0888043008203a2088cfe7048604940c780e0820b125c35386a3058a0b3a074c005005e)) (q (ReplayFast.packedGroup 6 0xc1fb800f100e3d148d480b70f2a073408b8f42801f000c7b886090162431c34287410f2a0a6400781e7034e00d47a184370591003e1968322800f002402183f7000e201c7a291a905ca00441a540098026003c001819b0002002488a81ef101600e43be8379036607ea009c00f05d6066c008c27305e9003e001809880130abc0628ffb10161df43ba81fb000600042d4820f0092285c1034007a252403417440058006011c0034003801e002427d80030009003e00480132292202c3da81930022009400786b30009004602180150012006426d8005001e0024009914910161ed48d5857307fe201c7a287750c1a068c23c91230242050401180111082099420240198012004c8a483ff101a1b9c00c84db0a15006610e80090026452440587b52356183421881eb07fe17ac40686e70efa1dd40c0818304ea1ce400c88c900d21fc200cc35306d2019483440158bd6001400a866d0012004c8a4880d0dce202c3da800f0646136c03d40158012004c8a4880b0f6a07342f3801507621bcc1914015800a1a3c00991491016186c2c38322801f003c009c0db07ed003e00484fb001e0d2492d80ad1e02005462d8012802f008c191400f801213ec0664009800a00040238017061e0d0400480c70032008414d9149003a202c40488070eea1df43a48f45276a009c179802b041e0c6c19282bf05de027c00789b90126044a015c0050002063c00480c7004a035c013830b05e6005c0108341003245244038f45276a20243a4880b0efa0a6c023912103360a4415f8655013e0de41c0834d0226022c5d8402780e60002010c01900020024063801706820014023818f062208847a888090e9200bc179836b2242088a00cc0010076005a004c001002e0d041878005008e063c00c860d001200dc1de914912b22024403802f0e92406436e89c505e61a14177800f1625002600c860d00123dc419c4009803200040c78005004208dc0048017008e087c14d8341061e202c40488070eea1d247a293b5042e00bc073833905e61a14177800f1372108404981a8804300840004017802e009c015909f04da421c50f4017804e00ac00c80c7002e2882015c0db03b5009e02180268043063c0104027800a011c0c780190c1a0adc15580c705820fdc1a58053053220243a4805a80470c449da81fa8033010c00c80bb0c1a0a441918f71053a01ba00cc043003200041e380bb07ee047200cc4a7031e0064010c02509f2037a00cc18f005e00140c7804301760fdc26a8009008e0a2409a80eb095e059c3b88018803b1a14015400b801607c2002c027000a009c011801d068245244039019062a00845894027804e0072011c01d0046009e9de8807203213845894023803a18340118037000b010c306801d000a02ec84e8a910fee031c7918aed0da5008e021801d0076260a010c027028d0076021801d05ca0d0402f880b00460434021801d05ca00841a0805f1016008c0138147053620243a4877d04fa001406382e9015e0afc32a809f05423e1c0e3832904d1008e010821d003a183400882e88043010c00e82e50682183417585ed040a0084159805f1016201c7a281108043007402182e5068200140638025015e017c34188090e921e3420c80310042008a018c01d00860b9400280c701920ba2011c269153603fc0e38838803b010c1fb918110121e8c4058043003a0bcc99792e103320f9430d86910b0e100a00fc0310399007603980058002496c1ff800501a1005627b8c8f0002229c23089b3005e02040b382d30c01001600083ff24b6001400a801392fa251c0094015816612ec780401380263812002c187031600140ad814f02b2008c66f8dd11ad2007c03e811913f23a540ec81eb007e005478183b50275004e6e8815f02d60204690401187e60f042f587750efa1ed41ee83e90c4e028c2c2400f801e133401e818f02c603f4040818f1041003e26a84e10026003c19c84db0002036426a84e1046e007424790c70022202a00ec4d509c2026a009c4d509c2136c0008041026a1ae4063801d0982023c0098045063600443ae880b2219004626d8001031e09f401384cd0eea1df415f809f02de041c049815100220f6a022c4e10c1a0d0409a80272266202c403877d1e8a011418881c10b8641ca022c4db0002063c13e8027099a0fcc15f8655013e05bc22681071c020544071816480830aac06382c101fe0d2a013c041008e176c013800e80830ddc013c03d004e01e40724027807a031c00984cd031e035c0638013004242f40e9818f26ba010404080ab10420eac0a88055004e0182020c02f02ce058c0cf8040807b136c0004033800600040218099003e41b488a819b0662012a001c0010086000c01980070132137c01e8d170fee3c8c1df9115137d00f62fa9139007900ce000804300660114270804f0c9209f412d83ff06c21dd404e83c5068229ca027c0c5013901160008003008602741a18341137d00ce30685e90002010c10e80370066403c04e84dd10261ffc40083430f6a1b9c01e804302820c1c50e807b143d00ce000860d006e010c01982b10d02137c24f40338066201c80c91428067183401b8043222a421c8a491430ffe1df43da860d09ba0112001c0010066000a025ca1d0f5628a2019cf2f0fee3c8c40086e70ffe1df419985f70065) (q (ReplayFast.packedGroup 4 0x2f42e6804d072a031c1ad82cd01d9001e0058001001a000c0078c63016a02e400380c70099001e0018001001600340078005219e318c05a805901720eec181808300ba001c2b9881d07f5003e00080030012010c00780570059003e0078009008600b2007c00100060292006c18f0001002e00180f28013000c000800b0012003401280d48013000c000800b01e60164038818f055e00241ae8519001e178c04b88ff003600040c7816322a20422004c0010006002c0798059048601c40c782af005e004447f812b0012097c91440098002090c0c7802f055e0022005c001031e003c005806b026604ac01488ff0023000400180ee8017003c10082af00160c32007c0730001002e0018001031e037401740098352058a003c01f05f500060018033000e0004004800b09360a3c00790cf07ca100c30a84f70d42418c134400f80120004003800b093608840a384f720c5002e002823904420c4411186150d41002600380010012003c867800301e600042018baf078209a417290c710161dd404c8a1700160bec2fc8205012a4c940cc400f86222ebc0a3400980060004002804904460c440ee8a3f218d001e0218003000e1a4c079800907ee003c1a8834b276a113c048880f02f23fec04a834c801f0874157800f0eb620248638016801f) (ReplayFast.packedGroup 1 0xd0006000405080050012010c0d840058002000c00380f10016000c000800d18c602d402c80b907760c1418190cf000a0504293808301ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30857 : (runProg 6 (evenMask 217) (s30857,get4 s30857 0) p30857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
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
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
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
  intro h15 h38 h42 h47 h58 h63 h64 h78 h87 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s30857 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1016 68),Z5397,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2047,Z6372,Z2047,Z2047⟩,⟨(R u117 Z2784 117),Z7474,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4343 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1212 87),Z5554,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u42 Z2253 42),Z6654,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u63 (R u57 Z3010 57) 63),(R Z7692 u94 94),(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨Z517,Z4639,Z517,Z517⟩,⟨(R Z1420 u32 32),Z5817,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2469,Z6942,Z2469,Z2469⟩,⟨Z3415,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z765 15),Z5111,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1782,(R (R Z6100 u64 64) u128 128),Z1782,Z1782⟩,⟨Z2680,Z7198,Z2680,Z2680⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4134,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1081,(R Z5423 u91 91),Z1081,Z1081⟩,⟨(R u57 Z2095 57),(R (R Z6446 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2878,Z7517,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z290 15),(R Z4380 u103 103),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u57 Z1254 57),Z5573,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2292 u106 106),Z6694,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3086,(R Z7733 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z574 68),Z4676,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1487,Z5840,Z1487,Z1487⟩,⟨(R Z2501 u128 128),(R (R Z7026 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3491⟩,⟨⟨(R u65 Z851 65),Z5169,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1834 4),Z6170,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2707,Z7274,Z2707,Z2707⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4178,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1123 u94 94),(R Z5478 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R u42 Z2157 42) u58 58),(R Z6524 u47 47),(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R u57 Z2922 57),(R (R Z7556 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4520 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1305,(R Z5729 u103 103),Z1305,Z1305⟩,⟨Z2336,(R Z6803 u47 47),Z2336,Z2336⟩,⟨(R (R (R Z3180 u58 58) u61 61) u64 64),Z7772,(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z4701,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5869,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2576,(R Z7085 u94 94),Z2576,Z2576⟩,Z3566⟩,⟨⟨Z914,(R (R Z5316 u91 91) u103 103),Z914,Z914⟩,⟨(R u53 (R u38 Z1874 38) 53),Z6234,(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨(R u53 Z2731 53),Z7337,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4294,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1173 87),(R Z5499 u91 91),(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨Z2222,Z6582,Z2222,Z2222⟩,⟨(R u121 Z2941 121),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4608,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1342,Z5792,Z1342,Z1342⟩,⟨(R u42 (R u38 Z2365 38) 42),(R Z6878 u47 47),(R u42 (R u38 Z2365 38) 42),(R u42 (R u38 Z2365 38) 42)⟩,⟨Z3331,(R (R Z7811 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5085,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u65 Z1692 65),Z6022,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,(R Z7149 u47 47),Z2635,Z2635⟩,Z3596⟩,⟨⟨(R u4 Z980 4),Z5338,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u38 Z1950 38),Z6322,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u117 Z2751 117),(R Z7420 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1043 53),Z5403,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2076,(R (R Z6398 u64 64) u128 128),Z2076,Z2076⟩,⟨Z2806,(R (R Z7482 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z212 65),(R Z4350 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1219 96),Z5559,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u42 Z2258 42),Z6666,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u57 Z3014 57),Z7708,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4644,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1438 96),Z5821,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z6970 u64 64) u128 128),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3422,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z797 78),(R Z5142 u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1805,Z6122,Z1805,Z1805⟩,⟨Z2690,(R (R Z7226 u64 64) u128 128),Z2690,Z2690⟩,Z3713⟩⟩,⟨⟨⟨Z35,Z4156,Z35,Z35⟩,⟨Z1088,(R Z5428 u91 91),Z1088,Z1088⟩,⟨(R u121 Z2126 121),Z6462,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2891,(R Z7522 u94 94),Z2891,Z2891⟩⟩,⟨⟨Z334,Z4393,Z334,Z334⟩,⟨(R u121 Z1279 121),Z5578,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2302,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2302,Z2302⟩,⟨Z3098,(R (R Z7745 u47 47) u94 94),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z583 68),Z4681,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1498 u94 94),Z5845,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2505 u128 128),(R Z7031 u47 47),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3501⟩,⟨⟨Z885,Z5174,Z885,Z885⟩,⟨(R u68 Z1848 68),Z6190,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2714,(R (R Z7282 u64 64) u128 128),Z2714,Z2714⟩,Z3760⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4254 u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1127 u94 94),(R Z5484 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R u42 Z2162 42) u58 58),(R Z6533 u94 94),(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z7567,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4533 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1313 u58 58),(R Z5735 u103 103),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2346,Z6831,Z2346,Z2346⟩,⟨(R Z3205 u128 128),(R (R Z7786 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z651 u79 79),Z4712,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1638 96),Z5970,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2599,(R (R Z7094 u64 64) u128 128),Z2599,Z2599⟩,Z3575⟩,⟨⟨Z932,(R Z5321 u91 91),Z932,Z932⟩,⟨(R u117 Z1914 117),Z6274,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2737 117),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4303,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1179 87),(R Z5504 u91 91),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2233,Z6602,Z2233,Z2233⟩,⟨(R u121 Z2945 121),(R Z7644 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4623,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,Z5798,Z1349,Z1349⟩,⟨(R u78 Z2390 78),(R (R Z6900 u64 64) u128 128),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3341,(R (R Z7817 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z706 15),(R Z5093 u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1706,Z6034,Z1706,Z1706⟩,⟨Z2660,(R (R Z7162 u64 64) u128 128),Z2660,Z2660⟩,Z3620⟩,⟨⟨(R u4 Z987 4),(R Z5370 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2001 u47 47),(R Z6338 u47 47),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2755 53),(R (R Z7443 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3914 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1058 117),Z5408,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z6410 u94 94),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u63 (R u53 Z2817 53) 63),(R (R Z7488 u64 64) u128 128),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨Z225,(R Z4355 u91 91),Z225,Z225⟩,⟨Z1224,Z5563,Z1224,Z1224⟩,⟨Z2275,Z6674,Z2275,Z2275⟩,⟨(R u121 Z3039 121),(R (R Z7717 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4656,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1452,Z5826,Z1452,Z1452⟩,⟨Z2484,Z7005,Z2484,Z2484⟩,⟨Z3430,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R u96 Z803 96),Z5159,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1816 u103 103),Z6140,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2695,(R (R Z7254 u47 47) u94 94),Z2695,Z2695⟩,Z3724⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4168,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1098,(R (R Z5458 u91 91) u103 103),Z1098,Z1098⟩,⟨(R u42 Z2138 42),(R Z6484 u47 47),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z2906 u128 128),(R (R (R Z7530 u64 64) u94 94) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z341 4),Z4400,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1290,Z5584,Z1290,Z1290⟩,⟨(R (R Z2319 u47 47) u61 61),(R (R Z6730 u64 64) u128 128),(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨Z3102,(R (R Z7756 u47 47) u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u68 Z590 68),Z4685,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1509,Z5853,Z1509,Z1509⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7052 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3527⟩,⟨⟨Z895,Z5180,Z895,Z895⟩,⟨(R u68 Z1857 68),Z6217,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2718,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2718,Z2718⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4280,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1160 87),(R Z5489 u91 91),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R Z2210 u47 47),(R Z6554 u94 94),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2933 121),(R (R Z7587 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4544 u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1329,(R Z5741 u103 103),Z1329,Z1329⟩,⟨(R u38 Z2350 38),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3209 u94 94),(R (R (R Z7795 u47 47) u64 64) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u78 Z683 78),Z4722,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5985,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2607,Z7123,Z2607,Z2607⟩,Z3583⟩,⟨⟨(R Z942 u23 23),(R Z5325 u91 91),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u38 Z1937 38),(R (R Z6290 u64 64) u128 128),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u117 Z2741 117),(R (R Z7387 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4314 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1195,(R Z5535 u103 103),Z1195,Z1195⟩,⟨Z2238,(R (R Z6628 u64 64) u128 128),Z2238,Z2238⟩,⟨(R u121 Z2977 121),(R (R Z7666 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z436,Z4629,Z436,Z436⟩,⟨Z1367,Z5804,Z1367,Z1367⟩,⟨(R (R Z2449 u79 79) u103 103),Z6913,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3355,(R Z7827 u47 47),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z711 15),(R Z5098 u91 91),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6054,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2665,(R Z7170 u47 47),Z2665,Z2665⟩,Z3671⟩,⟨⟨(R u68 Z1002 68),Z5387,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u38 Z2032 38),(R (R Z6346 u64 64) u128 128),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u53 (R u38 Z2759 38) 53),(R Z7458 u47 47),(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4126,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1067 117),Z5413,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6430,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7510,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4362 u91 91),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u57 Z1239 57),Z5568,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2287,(R (R Z6685 u64 64) u128 128),Z2287,Z2287⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R Z7726 u64 64) u128 128),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4667,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1471 u61 61),Z5833,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2491,Z7012,Z2491,Z2491⟩,Z3471⟩,⟨⟨(R u1 Z817 1),Z5165,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1827 4),(R Z6158 u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2700,(R (R Z7264 u64 64) u128 128),Z2700,Z2700⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4173,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1105,(R Z5473 u91 91),Z1105,Z1105⟩,⟨(R u42 Z2147 42),(R Z6494 u94 94),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R Z2910 u128 128),Z7540,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z351 4),Z4408,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1296,(R Z5723 u103 103),Z1296,Z1296⟩,⟨Z2323,(R (R Z6763 u64 64) u128 128),Z2323,Z2323⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7763 u47 47) u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z613 15),Z4694,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5860,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7078,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3547⟩,⟨⟨Z903,Z5187,Z903,Z903⟩,⟨(R u68 Z1863 68),Z6226,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2725 53),(R Z7304 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4290,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u87 Z1164 87),(R Z5494 u91 91),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2217,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2217,Z2217⟩,⟨(R u121 Z2937 121),(R (R Z7617 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4596,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1337 u94 94),(R Z5748 u103 103),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u38 Z2356 38),Z6861,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7802 u64 64) u128 128),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u78 Z691 78),Z5080,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z6002,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2611,(R (R Z7134 u47 47) u94 94),Z2611,Z2611⟩,Z3591⟩,⟨⟨Z970,Z5334,Z970,Z970⟩,⟨(R u38 Z1946 38),Z6306,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u117 Z2745 117),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3830⟩⟩,⟨⟨⟨Z175,(R Z4336 u91 91),Z175,Z175⟩,⟨(R (R Z1207 u23 23) u32 32),(R Z5539 u103 103),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2242,(R Z6642 u47 47),Z2242,Z2242⟩,⟨(R u63 (R u57 Z3000 57) 63),(R (R Z7684 u64 64) u128 128),(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R u78 Z478 78),Z4635,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1404,Z5809,Z1404,Z1404⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6928,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3376,(R Z7834 u47 47),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z719 15),Z5107,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1765,Z6086,Z1765,Z1765⟩,⟨Z2671,Z7184,Z2671,Z2671⟩,Z3680⟩,⟨⟨(R u68 Z1010 68),Z5392,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2038,Z6358,Z2038,Z2038⟩,⟨(R u53 (R u38 Z2763 38) 53),(R Z7465 u47 47),(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,Z5399,Z1023,Z1023⟩,⟨Z2050,Z6374,Z2050,Z2050⟩,⟨(R u117 Z2786 117),Z7475,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4344 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 (R u87 Z1213 87) 96),Z5555,(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨(R u42 Z2254 42),Z6658,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u63 (R u57 Z3011 57) 63),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4641,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1431 96),Z5818,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2472,(R Z6943 u47 47),Z2472,Z2472⟩,⟨Z3417,(R (R Z7842 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z767 15),Z5112,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1787,Z6102,Z1787,Z1787⟩,⟨Z2681,(R Z7199 u47 47),Z2681,Z2681⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4135,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,(R Z5424 u91 91),Z1082,Z1082⟩,⟨(R u121 Z2121 121),(R (R Z6448 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2880 u64 64),Z7518,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z296 15),Z4388,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u121 Z1268 121),Z5574,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2293,(R (R Z6698 u64 64) u128 128),Z2293,Z2293⟩,⟨Z3088,(R (R Z7738 u47 47) u94 94),Z3088,Z3088⟩⟩,⟨⟨(R u68 Z577 68),Z4678,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1495 u94 94),Z5841,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2502,Z7027,Z2502,Z2502⟩,Z3493⟩,⟨⟨Z859,Z5170,Z859,Z859⟩,⟨(R u4 Z1836 4),Z6174,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2709,(R (R Z7277 u64 64) u128 128),Z2709,Z2709⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4180,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1124 u94 94),(R Z5479 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R u42 Z2159 42) u58 58),Z6526,(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R u57 Z2926 57),(R (R Z7560 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4524 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1310 u58 58),(R Z5730 u103 103),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2342,(R (R Z6805 u64 64) u128 128),Z2342,Z2342⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7775 u64 64) u128 128),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z634 78),Z4702,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5954,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2581 u58 58),Z7086,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3568⟩,⟨⟨Z915,(R Z5318 u91 91),Z915,Z915⟩,⟨(R u53 (R u38 Z1879 38) 53),Z6242,(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨(R u53 Z2732 53),(R (R Z7342 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3793⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4296,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1176 87),(R Z5500 u91 91),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2223,(R (R Z6597 u64 64) u128 128),Z2223,Z2223⟩,⟨(R u121 Z2942 121),(R (R Z7632 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4616,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1343,Z5793,Z1343,Z1343⟩,⟨Z2377,(R (R Z6880 u64 64) u128 128),Z2377,Z2377⟩,⟨Z3333,(R Z7812 u47 47),Z3333,Z3333⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5086,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u65 Z1694 65),(R (R Z6026 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,(R (R Z7151 u64 64) u128 128),Z2639,Z2639⟩,Z3598⟩,⟨⟨(R u4 Z982 4),(R Z5365 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1981,Z6326,Z1981,Z1981⟩,⟨(R u117 Z2752 117),(R (R Z7422 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1044 u23 23),Z5404,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R (R Z2077 u102 102) u103 103),(R (R Z6400 u64 64) u128 128),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u53 Z2807 53),(R Z7483 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4352 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1221,Z5560,Z1221,Z1221⟩,⟨Z2267,(R (R Z6669 u64 64) u128 128),Z2267,Z2267⟩,⟨(R u57 Z3015 57),(R (R Z7711 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z546,Z4650,Z546,Z546⟩,⟨(R u96 Z1439 96),Z5823,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R Z6981 u64 64) u128 128),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3424,(R (R Z7848 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5145 u103 103),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R Z1813 u103 103),Z6126,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2692,(R (R Z7237 u64 64) u128 128),Z2692,Z2692⟩,Z3718⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4158,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1090,(R Z5429 u91 91),Z1090,Z1090⟩,⟨(R u121 Z2128 121),Z6470,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2897,(R Z7523 u94 94),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z335 4),Z4395,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),Z5579,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2313,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2313,Z2313⟩,⟨(R Z3099 u128 128),(R Z7746 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4682,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1499,Z5847,Z1499,Z1499⟩,⟨(R Z2506 u128 128),(R (R Z7033 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3503⟩,⟨⟨Z888,Z5175,Z888,Z888⟩,⟨(R u68 Z1851 68),Z6206,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2715,(R (R Z7286 u64 64) u128 128),Z2715,Z2715⟩,Z3761⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4258,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1128 u94 94),(R Z5485 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2189,(R Z6538 u94 94),Z2189,Z2189⟩,⟨(R u121 Z2930 121),Z7576,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4536 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1316,(R Z5736 u103 103),Z1316,Z1316⟩,⟨Z2347,(R (R Z6838 u64 64) u128 128),Z2347,Z2347⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z7790 u64 64) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u78 Z679 78),Z4714,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1640 96),Z5974,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2601,(R (R Z7106 u64 64) u128 128),Z2601,Z2601⟩,Z3579⟩,⟨⟨(R Z938 u23 23),(R Z5322 u91 91),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u117 Z1917 117),Z6278,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2738 117),(R (R Z7369 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4304,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1180 87),(R Z5506 u91 91),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2234,Z6606,Z2234,Z2234⟩,⟨(R u121 Z2973 121),(R (R Z7649 u47 47) u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4624,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,Z5800,Z1358,Z1358⟩,⟨(R (R Z2395 u102 102) u106 106),Z6902,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3351,(R (R Z7822 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z707 15),(R Z5094 u91 91),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1712,Z6038,Z1712,Z1712⟩,⟨Z2661,(R (R Z7166 u64 64) u128 128),Z2661,Z2661⟩,Z3642⟩,⟨⟨(R u4 Z989 4),(R Z5371 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2002 u47 47),(R Z6340 u47 47),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 (R u38 Z2756 38) 53),(R (R Z7450 u47 47) u94 94),(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3915 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5409,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R Z2081 u103 103),Z6418,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 Z2818 53),(R (R Z7500 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z228,(R Z4356 u91 91),Z228,Z228⟩,⟨(R u96 Z1226 96),Z5564,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2276,(R Z6677 u47 47),Z2276,Z2276⟩,⟨Z3052,(R Z7720 u47 47),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z555 4),Z4658,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1453,Z5828,Z1453,Z1453⟩,⟨Z2485,(R Z7006 u47 47),Z2485,Z2485⟩,Z3465⟩,⟨⟨(R u96 Z804 96),Z5161,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1818,Z6146,Z1818,Z1818⟩,⟨Z2697,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2697,Z2697⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4169,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1099,(R (R Z5460 u91 91) u103 103),Z1099,Z1099⟩,⟨(R u42 Z2140 42),Z6486,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R Z2907 u128 128),Z7531,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z345 4),Z4402,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1291,(R Z5718 u103 103),Z1291,Z1291⟩,⟨(R Z2320 u61 61),Z6737,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R Z3103 u128 128),(R (R (R Z7758 u64 64) u94 94) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4686,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1518,Z5855,Z1518,Z1518⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7067 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3530⟩,⟨⟨Z897,Z5181,Z897,Z897⟩,⟨(R u68 Z1859 68),Z6218,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2721 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4282,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1161 87),(R Z5490 u91 91),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z2212 u47 47),(R Z6562 u94 94),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2934 121),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z384,(R Z4545 u103 103),Z384,Z384⟩,⟨Z1330,(R Z5743 u103 103),Z1330,Z1330⟩,⟨Z2351,(R (R Z6855 u64 64) u128 128),Z2351,Z2351⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7796 u64 64) u128 128),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u78 Z685 78),Z4723,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5990 u94 94),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2608,Z7124,Z2608,Z2608⟩,Z3585⟩,⟨⟨(R u87 Z950 87),Z5331,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u38 Z1939 38),Z6294,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u117 Z2742 117),(R (R Z7391 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4316 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1198,(R Z5536 u103 103),Z1198,Z1198⟩,⟨Z2239,Z6630,Z2239,Z2239⟩,⟨(R u121 Z2979 121),(R (R Z7672 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z440,Z4632,Z440,Z440⟩,⟨Z1394,Z5805,Z1394,Z1394⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6914 u47 47),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3357,(R (R Z7829 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z713 15),(R Z5099 u91 91),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1762 u106 106),Z6074,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2666,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2666,Z2666⟩,Z3674⟩,⟨⟨(R u68 Z1004 68),Z5388,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u38 Z2033 38),(R (R Z6348 u64 64) u128 128),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u53 Z2760 53),(R (R Z7460 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4128,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),Z5415,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6434,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R Z7511 u64 64) u128 128),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4363 u91 91),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u57 Z1242 57),Z5569,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2289 u106 106),(R (R Z6686 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3075 u58 58) u64 64),(R (R Z7729 u64 64) u128 128),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4668,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1472 u61 61),Z5835,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2493,(R (R Z7015 u64 64) u128 128),Z2493,Z2493⟩,Z3479⟩,⟨⟨Z833,Z5166,Z833,Z833⟩,⟨(R u4 Z1828 4),Z6162,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2701,Z7266,Z2701,Z2701⟩,Z3737⟩⟩,⟨⟨⟨Z88,Z4174,Z88,Z88⟩,⟨Z1114,(R Z5474 u91 91),Z1114,Z1114⟩,⟨(R u42 Z2149 42),Z6498,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R Z2911 u128 128),(R (R Z7545 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z352 4),Z4410,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1299,(R Z5725 u103 103),Z1299,Z1299⟩,⟨Z2325,(R (R Z6792 u64 64) u128 128),Z2325,Z2325⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7765 u64 64) u94 94) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4696,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1553,Z5863,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7079 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3548⟩,⟨⟨Z908,Z5188,Z908,Z908⟩,⟨(R u68 Z1864 68),(R (R Z6229 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2726 53),(R (R Z7306 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4291,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1165 87),(R Z5495 u91 91),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2219,Z6570,Z2219,Z2219⟩,⟨(R u121 Z2938 121),(R Z7620 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4599,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1338,(R Z5750 u103 103),Z1338,Z1338⟩,⟨(R u42 (R u38 Z2359 38) 42),(R (R Z6862 u64 64) u128 128),(R u42 (R u38 Z2359 38) 42),(R u42 (R u38 Z2359 38) 42)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7804,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R u78 Z693 78),Z5081,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1659,Z6006,Z1659,Z1659⟩,⟨Z2613,(R (R (R Z7136 u64 64) u94 94) u128 128),Z2613,Z2613⟩,Z3593⟩,⟨⟨(R u4 Z973 4),Z5335,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u38 Z1947 38),(R Z6310 u94 94),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u117 Z2747 117),(R (R Z7397 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4338 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1208 u32 32),(R Z5540 u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u42 Z2243 42),Z6646,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z3001 57),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4636,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1410,Z5811,Z1410,Z1410⟩,⟨Z2454,(R Z6929 u47 47),Z2454,Z2454⟩,⟨Z3382,(R (R Z7836 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u15 Z722 15),Z5108,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1770,(R Z6092 u47 47),Z1770,Z1770⟩,⟨Z2674,(R Z7185 u47 47),Z2674,Z2674⟩,Z3682⟩,⟨⟨(R u68 Z1012 68),Z5393,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2039,(R Z6362 u94 94),Z2039,Z2039⟩,⟨(R u117 Z2780 117),(R (R Z7467 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3881,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1032 53),Z5400,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2055,Z6378,Z2055,Z2055⟩,⟨(R u117 Z2788 117),(R (R Z7478 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4346 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 (R u87 Z1216 87) 96),Z5556,(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨(R u42 Z2255 42),(R Z6661 u47 47),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u63 (R u57 Z3012 57) 63),(R (R Z7704 u64 64) u128 128),(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨(R Z543 u91 91),Z4642,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1432 96),Z5819,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z6945 u64 64) u128 128),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3418,(R Z7843 u47 47),Z3418,Z3418⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5113,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1789,Z6110,Z1789,Z1789⟩,⟨Z2684,(R (R Z7201 u64 64) u128 128),Z2684,Z2684⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4136,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1084,(R Z5425 u91 91),Z1084,Z1084⟩,⟨(R u121 Z2123 121),(R Z6454 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2881 u64 64),Z7520,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z304 u23 23),Z4390,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u121 Z1270 121),Z5575,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2294 u106 106),(R (R Z6700 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3092,(R (R (R Z7740 u64 64) u94 94) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u68 Z580 68),Z4679,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1496 u94 94),Z5843,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2503 u128 128),(R Z7028 u47 47),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3495⟩,⟨⟨Z864,Z5172,Z864,Z864⟩,⟨(R u4 Z1837 4),Z6178,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2710,Z7279,Z2710,Z2710⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4182,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1125,(R Z5481 u91 91),Z1125,Z1125⟩,⟨(R (R u42 Z2160 42) u58 58),(R (R Z6530 u64 64) u128 128),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u57 Z2927 57),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4528 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1311 u58 58),(R Z5732 u103 103),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2344,(R Z6826 u47 47),Z2344,Z2344⟩,⟨(R (R Z3183 u58 58) u61 61),(R Z7779 u47 47),(R (R Z3183 u58 58) u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z635 78),Z4704,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z5962,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R Z2582 u58 58),Z7087,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3570⟩,⟨⟨Z916,(R Z5319 u91 91),Z916,Z916⟩,⟨(R u53 (R u38 Z1881 38) 53),Z6258,(R u53 (R u38 Z1881 38) 53),(R u53 (R u38 Z1881 38) 53)⟩,⟨(R u53 Z2735 53),(R (R Z7352 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4298,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1177 87),(R Z5501 u91 91),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2224,(R (R Z6598 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u121 Z2943 121),Z7641,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4621,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1346,Z5794,Z1346,Z1346⟩,⟨(R u78 Z2378 78),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3335,(R (R Z7814 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5088 u91 91),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u65 Z1698 65),(R (R Z6028 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,(R (R Z7157 u64 64) u128 128),Z2649,Z2649⟩,Z3601⟩,⟨⟨(R u4 Z984 4),(R Z5366 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1984,Z6330,Z1984,Z1984⟩,⟨Z2753,(R (R Z7433 u64 64) u128 128),Z2753,Z2753⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5405,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R (R Z2078 u102 102) u103 103),Z6402,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u63 (R u53 Z2808 53) 63),(R (R Z7485 u64 64) u128 128),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4353 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1222 96),Z5561,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2273,(R (R Z6670 u64 64) u128 128),Z2273,Z2273⟩,⟨(R u121 Z3027 121),Z7712,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4652,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1444 u91 91),Z5824,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2481,(R (R Z6991 u64 64) u128 128),Z2481,Z2481⟩,⟨Z3427,(R (R (R Z7850 u47 47) u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z799 78),(R Z5146 u103 103),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1814 u103 103),(R Z6130 u94 94),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2693,(R (R Z7247 u64 64) u128 128),Z2693,Z2693⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4162,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1093,(R (R Z5456 u91 91) u103 103),Z1093,Z1093⟩,⟨(R Z2131 u106 106),Z6474,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2901,(R (R Z7528 u47 47) u94 94),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z339 4),Z4396,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1282 u91 91),Z5581,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2316 u47 47) u61 61),(R (R Z6710 u64 64) u128 128),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨(R Z3100 u128 128),(R (R (R Z7747 u64 64) u94 94) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4683,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1505,Z5848,Z1505,Z1505⟩,⟨Z2507,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2507,Z2507⟩,Z3505⟩,⟨⟨Z889,Z5176,Z889,Z889⟩,⟨(R u68 Z1853 68),Z6210,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2716,(R Z7287 u47 47),Z2716,Z2716⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4259,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u87 Z1157 87),(R Z5486 u91 91),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2198,(R Z6546 u94 94),Z2198,Z2198⟩,⟨(R u121 Z2931 121),(R (R Z7577 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4538 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1317,(R Z5739 u103 103),Z1317,Z1317⟩,⟨Z2348,(R Z6840 u94 94),Z2348,Z2348⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7791 u47 47),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u78 Z680 78),Z4716,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1649 96),Z5978,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2602,(R (R Z7117 u64 64) u128 128),Z2602,Z2602⟩,Z3581⟩,⟨⟨(R Z940 u23 23),(R Z5323 u91 91),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z6284 u47 47),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u117 Z2739 117),(R (R Z7382 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4306,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1181 87),(R Z5533 u103 103),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2236,Z6622,Z2236,Z2236⟩,⟨(R u121 Z2974 121),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4626,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1363,Z5802,Z1363,Z1363⟩,⟨Z2428,Z6908,Z2428,Z2428⟩,⟨Z3352,(R Z7824 u47 47),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z708 15),(R Z5095 u91 91),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u42 (R u38 Z1723 38) 42),Z6042,(R u42 (R u38 Z1723 38) 42),(R u42 (R u38 Z1723 38) 42)⟩,⟨Z2662,(R Z7167 u47 47),Z2662,Z2662⟩,Z3649⟩,⟨⟨(R u4 Z990 4),Z5383,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2003 u47 47),Z6342,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2757 53),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3954,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5410,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R Z2082 u102 102),Z6422,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u63 (R u53 Z2820 53) 63),Z7501,(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4358 u91 91),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1228 96),Z5566,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2278,(R Z6678 u47 47),Z2278,Z2278⟩,⟨Z3072,(R (R Z7722 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z557 4),Z4660,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1469 u61 61),Z5830,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2487,(R (R Z7008 u64 64) u128 128),Z2487,Z2487⟩,Z3469⟩,⟨⟨Z811,Z5162,Z811,Z811⟩,⟨(R u4 Z1822 4),Z6150,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2698,Z7261,Z2698,Z2698⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4170,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1101,(R (R Z5461 u91 91) u103 103),Z1101,Z1101⟩,⟨(R u42 Z2141 42),(R (R Z6490 u64 64) u128 128),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z2908,(R Z7536 u47 47),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z346 4),Z4404,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1293,(R Z5721 u103 103),Z1293,Z1293⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6745 u47 47),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R Z3104 u128 128),(R (R Z7760 u47 47) u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z599,Z4688,Z599,Z599⟩,⟨(R (R Z1521 u14 14) u32 32),Z5857,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7074,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3531⟩,⟨⟨Z899,Z5183,Z899,Z899⟩,⟨(R u68 Z1860 68),(R Z6222 u47 47),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2722 53),Z7298,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4286,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u87 Z1162 87),(R Z5491 u91 91),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R Z2215 u47 47),(R (R (R Z6565 u64 64) u94 94) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2935 121),Z7600,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z387,(R Z4547 u103 103),Z387,Z387⟩,⟨(R Z1335 u94 94),(R Z5744 u103 103),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u42 (R u38 Z2353 38) 42),Z6857,(R u42 (R u38 Z2353 38) 42),(R u42 (R u38 Z2353 38) 42)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7797,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4724,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5994,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2609,(R Z7125 u47 47),Z2609,Z2609⟩,Z3586⟩,⟨⟨(R u87 Z956 87),Z5332,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u38 Z1942 38),Z6298,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u117 Z2743 117),(R Z7392 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4326 u91 91) u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z5537 u103 103),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2240,Z6634,Z2240,Z2240⟩,⟨(R u121 Z2981 121),(R (R Z7677 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4633,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1398,Z5807,Z1398,Z1398⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R Z6916 u64 64) u128 128),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3373,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z716 15),(R Z5100 u91 91),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6078,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2667,(R (R Z7172 u64 64) u128 128),Z2667,Z2667⟩,Z3675⟩,⟨⟨(R u68 Z1006 68),Z5390,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u38 Z2034 38),Z6350,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u53 (R u38 Z2761 38) 53),Z7463,(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4130 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,(R (R Z5420 u91 91) u103 103),Z1076,Z1076⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z6440 u47 47),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z2859,Z7514,Z2859,Z2859⟩⟩,⟨⟨(R Z277 u102 102),(R Z4364 u91 91),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u57 Z1248 57),Z5570,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2290 u106 106),(R (R Z6688 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3076 u58 58),(R (R (R Z7731 u47 47) u64 64) u128 128),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R u4 Z564 4),Z4673,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1473 u61 61),Z5838,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2495,(R (R Z7021 u64 64) u128 128),Z2495,Z2495⟩,Z3488⟩,⟨⟨(R u65 Z840 65),Z5167,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1831 4),(R (R Z6166 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2703,Z7268,Z2703,Z2703⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4175,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1115,(R Z5476 u91 91),Z1115,Z1115⟩,⟨(R u42 Z2151 42),Z6501,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2920 57),(R (R Z7551 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4414,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1300,(R Z5726 u103 103),Z1300,Z1300⟩,⟨Z2330,Z6795,Z2330,Z2330⟩,⟨Z3158,(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z631 78),Z4697,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u15 Z1565 15),Z5864,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7081 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3550⟩,⟨⟨Z911,Z5190,Z911,Z911⟩,⟨Z1865,(R (R Z6230 u64 64) u128 128),Z1865,Z1865⟩,⟨(R u53 Z2728 53),(R (R Z7319 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4292,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1169 87),(R Z5496 u91 91),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2220,Z6577,Z2220,Z2220⟩,⟨(R u121 Z2939 121),(R (R Z7622 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4600,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1339 u94 94),Z5789,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u42 Z2360 42),(R Z6871 u47 47),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3317,(R Z7805 u47 47),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z696 78),Z5082,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u1 Z1663 1),Z6010,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,(R Z7142 u47 47),Z2623,Z2623⟩,Z3594⟩,⟨⟨(R u4 Z976 4),Z5336,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u38 Z1948 38),Z6314,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u117 Z2748 117),(R Z7408 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4340 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 (R u87 Z1210 87) 96),Z5551,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨(R u42 Z2245 42),(R (R Z6650 u64 64) u128 128),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z3002 57),(R (R Z7687 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z493,Z4637,Z493,Z493⟩,⟨(R Z1415 u32 32),Z5812,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2465,(R (R Z6931 u64 64) u128 128),Z2465,Z2465⟩,⟨Z3412,(R Z7837 u47 47),Z3412,Z3412⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z5109,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1773,Z6094,Z1773,Z1773⟩,⟨Z2677,(R (R Z7187 u64 64) u128 128),Z2677,Z2677⟩,Z3684⟩,⟨⟨(R u68 Z1013 68),Z5394,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u38 Z2042 38),(R Z6364 u94 94),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u117 Z2781 117),Z7470,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1041 53),Z5401,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2073,Z6394,Z2073,Z2073⟩,⟨(R Z2805 u102 102),Z7479,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4349 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 (R u87 Z1217 87) 96),Z5557,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨(R u42 Z2256 42),(R Z6662 u47 47),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 Z3013 57),Z7707,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4643,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1433 96),Z5820,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2476 u47 47),(R (R Z6958 u64 64) u128 128),(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3420,(R (R Z7845 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5141 u103 103),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1799,Z6114,Z1799,Z1799⟩,⟨Z2689,(R (R Z7214 u64 64) u128 128),Z2689,Z2689⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4148 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1087,(R Z5427 u91 91),Z1087,Z1087⟩,⟨(R u121 Z2125 121),(R Z6456 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2883 u64 64),(R (R Z7521 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4392,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1271 121),Z5577,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2295,(R (R (R Z6705 u47 47) u64 64) u128 128),Z2295,Z2295⟩,⟨Z3094,(R Z7744 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u68 Z581 68),Z4680,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1497 u94 94),Z5844,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2504 u128 128),(R (R Z7030 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3498⟩,⟨⟨Z882,Z5173,Z882,Z882⟩,⟨(R u4 Z1838 4),Z6182,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2713,(R Z7280 u47 47),Z2713,Z2713⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4184,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1126 u94 94),(R Z5482 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R u42 Z2161 42) u58 58),(R (R Z6532 u64 64) u128 128),(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R u57 Z2928 57),(R (R Z7566 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4532 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1312 u58 58),(R Z5734 u103 103),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2345,(R (R Z6828 u64 64) u128 128),Z2345,Z2345⟩,⟨(R (R Z3184 u58 58) u64 64),(R Z7784 u47 47),(R (R Z3184 u58 58) u64 64),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨Z644,Z4710,Z644,Z644⟩,⟨(R u96 Z1637 96),Z5966,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2585 u58 58),(R Z7092 u47 47),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3574⟩,⟨⟨Z917,(R Z5320 u91 91),Z917,Z917⟩,⟨(R u53 Z1885 53),Z6270,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7359 u47 47) u94 94),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4302,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1178 87),(R Z5503 u91 91),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2225,(R (R Z6600 u64 64) u128 128),Z2225,Z2225⟩,⟨(R u121 Z2944 121),(R (R Z7642 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4622,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1347,Z5796,Z1347,Z1347⟩,⟨(R u78 Z2384 78),(R (R Z6883 u64 64) u128 128),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3337,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z5091 u91 91) u103 103),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u65 Z1700 65),Z6030,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,(R Z7160 u47 47),Z2659,Z2659⟩,Z3613⟩,⟨⟨(R u4 Z986 4),(R Z5369 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1998 u47 47),Z6334,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2754 53),(R Z7441 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1056 117),Z5406,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2079 u102 102) u103 103),Z6406,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u53 Z2809 53),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4354 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1223 96),Z5562,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2274,(R (R Z6672 u64 64) u128 128),Z2274,Z2274⟩,⟨(R u121 Z3028 121),Z7714,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4653,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,Z5825,Z1447,Z1447⟩,⟨Z2482,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2482,Z2482⟩,⟨Z3428,(R (R Z7851 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z5158,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1815,Z6134,Z1815,Z1815⟩,⟨Z2694,(R Z7253 u94 94),Z2694,Z2694⟩,Z3721⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4166,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1094,(R (R Z5457 u91 91) u103 103),Z1094,Z1094⟩,⟨(R u42 Z2137 42),Z6478,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z2904,(R Z7529 u94 94),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z340 4),Z4398,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1288,Z5582,Z1288,Z1288⟩,⟨(R (R Z2318 u47 47) u61 61),(R (R Z6712 u64 64) u128 128),(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨(R Z3101 u128 128),(R (R (R Z7753 u64 64) u94 94) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4684,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1507,Z5850,Z1507,Z1507⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7036 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3521⟩,⟨⟨Z890,Z5179,Z890,Z890⟩,⟨(R u68 Z1854 68),Z6214,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2717,(R (R Z7289 u64 64) u128 128),Z2717,Z2717⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4272 u103 103),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1158 87),(R Z5488 u91 91),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2204,(R Z6550 u94 94),Z2204,Z2204⟩,⟨(R u121 Z2932 121),Z7586,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4540 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1328,(R Z5740 u103 103),Z1328,Z1328⟩,⟨(R u42 Z2349 42),(R (R Z6845 u47 47) u94 94),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z7793 u64 64) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u78 Z682 78),Z4721,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5982,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2606,Z7120,Z2606,Z2606⟩,Z3582⟩,⟨⟨Z941,(R Z5324 u91 91),Z941,Z941⟩,⟨(R u38 Z1935 38),Z6286,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u117 Z2740 117),(R Z7385 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4308,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1182,(R Z5534 u103 103),Z1182,Z1182⟩,⟨Z2237,(R (R Z6626 u64 64) u128 128),Z2237,Z2237⟩,⟨(R u121 Z2976 121),(R (R Z7659 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4628,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1364,Z5803,Z1364,Z1364⟩,⟨(R (R Z2448 u103 103) u127 127),Z6910,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3353,(R (R Z7826 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z710 15),(R Z5096 u91 91),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u42 (R u38 Z1729 38) 42),Z6050,(R u42 (R u38 Z1729 38) 42),(R u42 (R u38 Z1729 38) 42)⟩,⟨Z2663,(R (R Z7169 u64 64) u128 128),Z2663,Z2663⟩,Z3651⟩,⟨⟨(R u68 Z999 68),Z5386,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2030,(R (R Z6345 u64 64) u128 128),Z2030,Z2030⟩,⟨(R u53 Z2758 53),Z7457,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3966,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5412,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2083,Z6426,Z2083,Z2083⟩,⟨(R u117 Z2833 117),(R Z7509 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4361 u91 91),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1235,Z5567,Z1235,Z1235⟩,⟨Z2285,Z6682,Z2285,Z2285⟩,⟨(R (R Z3073 u58 58) u64 64),Z7723,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4665,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1470 u61 61),Z5832,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2489,Z7010,Z2489,Z2489⟩,Z3470⟩,⟨⟨(R u1 Z814 1),Z5163,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1825 4),Z6154,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2699,(R Z7262 u47 47),Z2699,Z2699⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4172,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1103,(R (R Z5462 u91 91) u103 103),Z1103,Z1103⟩,⟨(R u42 Z2145 42),(R (R Z6492 u64 64) u128 128),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z2909 u128 128),(R (R Z7538 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z347 4),Z4406,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1294,(R Z5722 u103 103),Z1294,Z1294⟩,⟨Z2322,(R (R Z6747 u64 64) u128 128),Z2322,Z2322⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z611 15),Z4693,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R (R Z1523 u14 14) u32 32),Z5858,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7077,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3546⟩,⟨⟨Z901,Z5185,Z901,Z901⟩,⟨(R u68 Z1862 68),(R Z6224 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2724 53),Z7303,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4288,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1163 87),(R Z5492 u91 91),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2216,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2216,Z2216⟩,⟨(R u121 Z2936 121),(R (R Z7604 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4548 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1336 u94 94),(R Z5747 u103 103),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u42 Z2354 42),(R Z6860 u47 47),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7799,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R Z5073 u91 91),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6000,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2610,(R (R Z7127 u64 64) u128 128),Z2610,Z2610⟩,Z3589⟩,⟨⟨(R Z967 u91 91),Z5333,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u38 Z1945 38),Z6302,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u117 Z2744 117),(R (R Z7394 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4328 u91 91) u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1206 u23 23) u32 32),(R Z5538 u103 103),(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨Z2241,Z6638,Z2241,Z2241⟩,⟨Z2999,(R (R Z7681 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z472 78),Z4634,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1403,Z5808,Z1403,Z1403⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6923,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3375,(R (R Z7832 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z717 15),(R Z5104 u103 103),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R (R Z1764 u102 102) u106 106),Z6082,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2668,Z7179,Z2668,Z2668⟩,Z3677⟩,⟨⟨(R u68 Z1008 68),Z5391,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2035,Z6354,Z2035,Z2035⟩,⟨(R u53 Z2762 53),Z7464,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4132 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,(R Z5422 u91 91),Z1077,Z1077⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6442,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z2865,Z7516,Z2865,Z2865⟩⟩,⟨⟨Z281,(R Z4378 u103 103),Z281,Z281⟩,⟨(R u57 Z1253 57),Z5572,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2291 u106 106),(R Z6690 u47 47),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R Z3078 u58 58) u64 64),(R (R Z7732 u64 64) u128 128),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4674,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1485,Z5839,Z1485,Z1485⟩,⟨Z2498,Z7023,Z2498,Z2498⟩,Z3489⟩,⟨⟨(R u65 Z845 65),Z5168,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1833 4),(R (R Z6168 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2706,(R (R Z7271 u64 64) u128 128),Z2706,Z2706⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4176,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1118,(R Z5477 u91 91),Z1118,Z1118⟩,⟨(R u42 Z2154 42),Z6514,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u57 Z2921 57),(R Z7554 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4416,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1302,(R Z5728 u103 103),Z1302,Z1302⟩,⟨Z2334,Z6800,Z2334,Z2334⟩,⟨(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R (R Z7768 u64 64) u94 94) u128 128),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4700,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u63 Z1566 63),Z5866,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2560,Z7084,Z2560,Z2560⟩,Z3563⟩,⟨⟨Z913,(R Z5313 u91 91),Z913,Z913⟩,⟨Z1871,(R (R Z6232 u64 64) u128 128),Z1871,Z1871⟩,⟨(R u53 Z2729 53),(R (R Z7331 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4293,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1172 87),(R Z5497 u91 91),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2221,Z6581,Z2221,Z2221⟩,⟨(R u121 Z2940 121),(R (R Z7626 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4604,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1340 u94 94),Z5790,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u38 Z2362 38),(R (R Z6873 u64 64) u128 128),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3325,(R (R Z7807 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5084,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u65 Z1689 65),Z6014,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,(R (R Z7144 u64 64) u128 128),Z2634,Z2634⟩,Z3595⟩,⟨⟨(R u4 Z978 4),Z5337,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u38 Z1949 38),Z6318,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u117 Z2750 117),(R (R Z7410 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4341 u91 91),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u87 Z1211 87),Z5552,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2248,(R (R Z6652 u64 64) u128 128),Z2248,Z2248⟩,⟨(R u57 Z3003 57),(R Z7689 u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4638,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1419 u32 32),Z5814,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2467,Z6937,Z2467,Z2467⟩,⟨Z3413,(R (R Z7839 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z758,Z5110,Z758,Z758⟩,⟨Z1776,(R (R Z6098 u64 64) u128 128),Z1776,Z1776⟩,⟨Z2679,Z7193,Z2679,Z2679⟩,Z3686⟩,⟨⟨(R u68 Z1015 68),Z5395,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u38 Z2044 38),Z6370,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u117 Z2783 117),(R (R Z7473 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30857 ok30857)
