import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s27932 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1294341) (lf 90117) (lf 90117)) (node (lf 7046832169) (lf 1135039058096914544) (lf 7046832169) (lf 7046832169)) (node (lf 1712209) (lf 9371954909019137376334) (lf 1712209) (lf 1712209)) (node (lf 1085498367650955440) (lf 5903651739295679725588) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1006739467) (lf 12080021509) (lf 1006739467) (lf 1006739467)) (node (lf 12550840499) (lf 1144050653250650156) (lf 12550840499) (lf 12550840499)) (node (lf 136904298930329) (lf 9372081028500401651824) (lf 136904298930329) (lf 136904298930329)) (node (lf 1121531563521933528) (lf 6936714446720102334490) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7748434236364146507923) (lf 15301640197) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124077) (lf 12080218164) (lf 4094124077) (lf 4094124077)) (node (lf 130307766132933) (lf 1022420480512458788) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522861) (lf 107763951239216) (lf 3522861) (lf 3522861))) (node (node (lf 6241624077) (lf 11678236718) (lf 6241624077) (lf 6241624077)) (node (lf 8486466157489772093574) (lf 8265105217603160948794) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958125) (lf 6936696424625011425292) (lf 1958125) (lf 1958125)) (lf 3457381))) (node (node (node (lf 1335435) (lf 95666571690028) (lf 1335435) (lf 1335435)) (node (lf 3959808043) (lf 12080021548) (lf 3959808043) (lf 3959808043)) (node (lf 1080987069898670280) (lf 136354475212896) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2023635) (lf 6936714443421567451156) (lf 2023635) (lf 2023635))) (node (node (lf 79174300680324) (lf 102259682131973) (lf 79174300680324) (lf 79174300680324)) (node (lf 101716973740181) (lf 8412553062806469427246) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510321741) (lf 1022420479036063758) (lf 6510321741) (lf 6510321741)) (node (lf 139104127525053) (lf 90170691190816) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 963857191810515078) (lf 17046683653) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2089135) (lf 117659824472116) (lf 2089135) (lf 2089135)) (node (lf 128108608413863) (lf 1022425979681292348) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522871) (lf 7969885255928744820796) (lf 3522871) (lf 3522871))) (node (node (lf 1297089471455625232) (lf 927843788423544890) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15638012103) (lf 1008919572671742028) (lf 15638012103) (lf 15638012103)) (node (lf 8389501029) (lf 101164465455116) (lf 8389501029) (lf 8389501029)) (lf 3441009))) (node (node (node (lf 319495) (lf 125353251864620) (lf 319495) (lf 319495)) (node (lf 11142328842871013457958) (lf 117653516156972) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 52232775721031) (lf 139654620758136) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980549861) (lf 936830092662407188) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214731791) (lf 1144016568994218042) (lf 2214731791) (lf 2214731791)) (node (lf 1396180759429398566) (lf 117659421818926) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 53332689952801) (lf 1022408384944848918) (lf 53332689952801) (lf 53332689952801)) (node (lf 3514795) (lf 114359947362336) (lf 3514795) (lf 3514795))) (node (node (lf 12416393365) (lf 1117018060839911524) (lf 12416393365) (lf 12416393365)) (node (lf 103366442483872) (lf 9150611980239078457396) (lf 103366442483872) (lf 103366442483872)) (node (lf 108807751488355205353373736) (lf 15235514460) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162439) (lf 7969930296323065118788) (lf 3162439) (lf 3162439))) (node (node (lf 12013887651) (lf 13825720398) (lf 12013887651) (lf 12013887651)) (node (lf 51132458688581) (lf 1035945568885194828) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449927727) (lf 6124994650483552600078) (lf 7449927727) (lf 7449927727)) (lf 3187075))) (node (node (node (lf 1106053) (lf 927837189810274350) (lf 1106053) (lf 1106053)) (node (lf 62125695672337) (lf 17046683692) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076770979996205891734) (lf 8855473106447699329120) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130791) (lf 8560117995003019984918) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879587985) (lf 1026933971449659397) (lf 11879587985) (lf 11879587985)) (node (lf 1531963) (lf 9298194936729743179822) (lf 1531963) (lf 1531963)) (node (lf 123709823778976) (lf 1022407286104293408) (lf 123709823778976) (lf 123709823778976)) (node (lf 3162391) (lf 6789194543922755797030) (lf 3162391) (lf 3162391))) (node (node (lf 6241394715) (lf 98966650126380) (lf 6241394715) (lf 6241394715)) (node (lf 1026930679425286276) (lf 1116994970222952506) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150666052579048063176) (lf 7969660049559096819724) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260753) (lf 13959413840) (lf 3260753) (lf 3260753))) (node (node (lf 127004935774371) (lf 1008923974879150166) (lf 127004935774371) (lf 127004935774371)) (node (lf 43435743043599) (lf 1144052852273938508) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577312605488510992464) (lf 846754801579950094) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 98965106622469)))) (node (node (node (node (lf 548875) (lf 117658348077063) (lf 548875) (lf 548875)) (node (lf 12416524455) (lf 1144052854421438588) (lf 12416524455) (lf 12416524455)) (node (lf 62128917192781) (lf 9298276019115222040654) (lf 62128917192781) (lf 62128917192781)) (node (lf 958547) (lf 8117261028144852451348) (lf 958547) (lf 958547))) (node (node (lf 10403029131) (lf 1008905279020367877) (lf 10403029131) (lf 10403029131)) (node (lf 12550824083) (lf 7600869301964008489006) (lf 12550824083) (lf 12550824083)) (node (lf 1117012018962432152) (lf 1022401787203895308) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1121531562716496056) (lf 8117414153830718210074) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 810731505810817156) (lf 15436128358) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723570810925) (lf 1035926877187440692) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074085041039229124) (lf 1022425978204897318) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457327) (lf 120958090969136) (lf 3457327) (lf 3457327))) (node (node (lf 88521357615255) (lf 1116988375703683118) (lf 88521357615255) (lf 88521357615255)) (node (lf 5436416071) (lf 8412724206189379584058) (lf 5436416071) (lf 5436416071)) (node (lf 1958115) (lf 720652912501719052) (lf 1958115) (lf 1958115)) (lf 3408231))) (node (node (node (lf 1597603) (lf 102258474057733) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 1144013269854748716) (lf 26941055131685) (lf 26941055131685)) (node (lf 8855446076609906933904) (lf 131956697071716) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1728691) (lf 96766955749396) (lf 1728691) (lf 1728691))) (node (node (lf 9961448974183116652550) (lf 12483338298) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103916265447573) (lf 927837185985052718) (lf 103916265447573) (lf 103916265447573)) (node (lf 16913268957) (lf 15234875406) (lf 16913268957) (lf 16913268957)) (node (lf 139104060407996) (lf 7969822190140798730272) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 5972893719) (lf 1008923973335646294) (lf 5972893719) (lf 5972893719)) (node (lf 17114194079) (lf 131953475846196) (lf 17114194079) (lf 17114194079)) (node (lf 9076870068535266394278) (lf 1022435875957178438) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309881) (lf 114361826410556) (lf 3309881) (lf 3309881))) (node (node (lf 123705863954577) (lf 1026922980225876026) (lf 123705863954577) (lf 123705863954577)) (node (lf 14564335817) (lf 1117005965339246668) (lf 14564335817) (lf 14564335817)) (node (lf 8389500973) (lf 107761535320076) (lf 8389500973) (lf 8389500973)) (lf 3359091))) (node (node (node (lf 1368199) (lf 136348368306220) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 136347495530540) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 9298167937122211463254) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 120956211920916) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 1105996) (lf 3288473613) (lf 3288473613)) (node (lf 3825639465) (lf 131953073193006) (lf 3825639465) (lf 3825639465)) (node (lf 53332287299617) (lf 1022431474689376278) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211529) (lf 10738188320) (lf 3211529) (lf 3211529))) (node (node (lf 14564139161) (lf 1144039658604183652) (lf 14564139161) (lf 14564139161)) (node (lf 13356277955) (lf 9371981916323250487348) (lf 13356277955) (lf 13356277955)) (node (lf 136905372803303) (lf 5903597691702104670220) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342663) (lf 8560262135479863541828) (lf 3342663) (lf 3342663))) (node (node (lf 88253503491431971867082756) (lf 1080977170870698062) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132727140365) (lf 1026943867054456908) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194343) (lf 6493974567954688507918) (lf 16175194343) (lf 16175194343)) (lf 3416479))) (node (node (node (lf 1646727) (lf 1026916381478387758) (lf 1646727) (lf 1646727)) (node (lf 11879702697) (lf 1135024762163740716) (lf 11879702697) (lf 11879702697)) (node (lf 66526963769431) (lf 9298194966416557129828) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 8117414151631694954518) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 1080977169327194190) (lf 1204243) (lf 1204243)) (node (lf 11585104749883086422042) (lf 9298276001523035996206) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 843875) (lf 1022420480244023328) (lf 843875) (lf 843875)) (node (lf 3293463) (lf 101166210285606) (lf 3293463) (lf 3293463))) (node (node (lf 4093861901) (lf 1294380) (lf 4093861901) (lf 4093861901)) (node (lf 56630687899719) (lf 7896134307331279798330) (lf 56630687899719) (lf 56630687899719)) (node (lf 9150666052579047833768) (lf 81373255860236) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3277145) (lf 127557845188696) (lf 3277145) (lf 3277145))) (node (node (lf 1035920284480454790) (lf 1117010365936238678) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912858300615) (lf 126457662455886) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312604388730732592) (lf 882783598598979598) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 10604290092)))) (node (node (node (node (lf 1204357) (lf 125354929872996) (lf 1204357) (lf 1204357)) (node (lf 15637749925) (lf 963865983540641836) (lf 15637749925) (lf 15637749925)) (node (lf 101553901350691461164236816) (lf 125358687682646) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811091) (lf 6789122476433113088020) (lf 811091) (lf 811091))) (node (node (lf 11476787339) (lf 1035926879268028468) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286613) (lf 8855247898978539700270) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832722075) (lf 1022420478901846028) (lf 14832722075) (lf 14832722075)) (node (lf 1007675) (lf 114359544709146) (lf 1007675) (lf 1007675))) (node (node (lf 10256777027746147745798) (lf 16643981317) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16980091067) (lf 1144013269854945332) (lf 16980091067) (lf 16980091067)) (node (lf 9003074083391570215076) (lf 1022420481317765168) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309873) (lf 114361557975096) (lf 3309873) (lf 3309873))) (node (node (lf 10805829783) (lf 12080889908) (lf 10805829783) (lf 10805829783)) (node (lf 5973286981) (lf 9298185936127558189114) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 7231862344203410636812) (lf 1859755) (lf 1859755)) (lf 3178857))) (node (node (node (lf 303109) (lf 9060319276) (lf 303109) (lf 303109)) (node (lf 33538124849165) (lf 963872580610506796) (lf 33538124849165) (lf 33538124849165)) (node (lf 1761491) (lf 131956831289446) (lf 1761491) (lf 1761491)) (node (lf 8121131109) (lf 101165002326036) (lf 8121131109) (lf 8121131109))) (node (node (lf 113811198828687) (lf 1026922978548154426) (lf 113811198828687) (lf 113811198828687)) (node (lf 134702322458773) (lf 1026916379263598638) (lf 134702322458773) (lf 134702322458773)) (node (lf 69825364418639) (lf 1022413882368851988) (lf 69825364418639) (lf 69825364418639)) (node (lf 1720444884832141422) (lf 103364830920736) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 3825475609) (lf 1135024762902249558) (lf 3825475609) (lf 3825475609)) (node (lf 1548449) (lf 9150548929844295155764) (lf 1548449) (lf 1548449)) (node (lf 62129454243941) (lf 124808529166416) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473723) (lf 990895278423507004) (lf 3473723) (lf 3473723))) (node (node (lf 1008894837821472912) (lf 1144016570537721914) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5302231115) (lf 15033172044) (lf 5302231115) (lf 5302231115)) (node (lf 16980484325) (lf 114358605185036) (lf 16980484325) (lf 16980484325)) (lf 3539315))) (node (node (node (lf 598023) (lf 139646432804869) (lf 598023) (lf 598023)) (node (lf 11745452175) (lf 1135020364117164076) (lf 11745452175) (lf 11745452175)) (node (lf 135804250415303) (lf 9298194958719975735382) (lf 135804250415303) (lf 135804250415303)) (node (lf 991351) (lf 6789122477532624715798) (lf 991351) (lf 991351))) (node (node (lf 5436219409) (lf 138546787221509) (lf 5436219409) (lf 5436219409)) (node (lf 12416622761) (lf 8855401021365870575662) (lf 12416622761) (lf 12416622761)) (node (lf 12986944727638820388896) (lf 15234940950) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3326217) (lf 7969741127546529169444) (lf 3326217) (lf 3326217))) (node (node (lf 10671579275) (lf 1135039055815114757) (lf 10671579275) (lf 10671579275)) (node (lf 14161600707) (lf 9372062981116543303732) (lf 14161600707) (lf 14161600707)) (node (lf 136904835915945) (lf 5682263784414951669772) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440973) (lf 114362497499206) (lf 3440973) (lf 3440973))) (node (node (lf 810740302977712260) (lf 14362591318) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 100344827885064449117683724) (lf 1117018059967332428) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718439) (lf 6125057700878335901710) (lf 17114718439) (lf 17114718439)) (lf 3539325))) (node (node (node (lf 1646725) (lf 1144009971319816197) (lf 1646725) (lf 1646725)) (node (lf 132503030849681) (lf 1080989262411497516) (lf 132503030849681) (lf 132503030849681)) (node (lf 12691900403601495359512) (lf 9298276031209849946212) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13872496543863466164280) (lf 120956346138646) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10403094675) (lf 1144027564110495822) (lf 10403094675) (lf 10403094675)) (node (lf 103916399583387) (lf 7600896326860307644468) (lf 103916399583387) (lf 103916399583387)) (node (lf 1859747) (lf 1022435873407041568) (lf 1859747) (lf 1859747)) (node (lf 3244321) (lf 118758396592166) (lf 3244321) (lf 3244321))) (node (node (lf 4093911061) (lf 126454441230380) (lf 4093911061) (lf 4093911061)) (node (lf 127008023060679) (lf 117660227125306) (lf 127008023060679) (lf 127008023060679)) (node (lf 893003) (lf 6789095450437302304780) (lf 893003) (lf 893003)) (lf 3318163)) (node (node (lf 2751782949) (lf 1035951070201561184) (lf 2751782949) (lf 2751782949)) (node (lf 113813078204559) (lf 139651802185806) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057856721) (lf 118756785979406) (lf 132507057856721) (lf 132507057856721)) (lf 98966650126341)))) (node (node (node (node (lf 1204359) (lf 136350046150776) (lf 1204359) (lf 1204359)) (node (lf 8560118009301034123428) (lf 1144009971319816236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 123709085573265) (lf 138552827412566) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007267) (lf 8117288049742616723476) (lf 2007267) (lf 2007267))) (node (node (lf 7453250302387237781643) (lf 1135006071204577332) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593337364) (lf 7600896323561772761134) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 120960373571738) (lf 1044959917515800588) (lf 120960373571738) (lf 120960373571738)) (node (lf 14020088513050675216444) (lf 10335535130) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 711652314142883974) (lf 16912449541) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1532079) (lf 8855364995867386429492) (lf 1532079) (lf 1532079)) (node (lf 108203214782563847118798886) (lf 15235153968) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522869) (lf 127555697705016) (lf 3522869) (lf 3522869))) (node (node (lf 10671579279) (lf 1116991674238566452) (lf 10671579279) (lf 10671579279)) (node (lf 7047159881) (lf 9298276008120105762874) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 96766418878476) (lf 7584194661) (lf 7584194661)) (lf 3506539))) (node (node (node (lf 1351813) (lf 1089580) (lf 1351813) (lf 1351813)) (node (lf 90673421238057828838834188) (lf 1135009369000722476) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728659) (lf 136355548954736) (lf 1728659) (lf 1728659)) (node (lf 7852564533) (lf 103364025614356) (lf 7852564533) (lf 7852564533))) (node (node (lf 7600842271574581174406) (lf 1116994971229945914) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 9002839869819446395028) (lf 8265069182209072152622) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332690051153) (lf 15234924564) (lf 53332690051153) (lf 53332690051153)) (node (lf 17114775790) (lf 7674737335355692335136) (lf 17114775790) (lf 17114775790))) (node (node (lf 10805780631) (lf 1135030259721961477) (lf 10805780631) (lf 10805780631)) (node (lf 12685090993) (lf 8486511179185817124916) (lf 12685090993) (lf 12685090993)) (node (lf 66528037642343) (lf 1022438076188426328) (lf 66528037642343) (lf 66528037642343)) (node (lf 3547567) (lf 127555966140476) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 125354929586252) (lf 11476967587) (lf 11476967587)) (node (lf 13893197963) (lf 16643981388) (lf 13893197963) (lf 13893197963)) (node (lf 7584211023) (lf 9396011020) (lf 7584211023) (lf 7584211023)) (lf 3424633))) (node (node (node (lf 204817) (lf 810743599364210734) (lf 204817) (lf 204817)) (node (lf 26941189365801) (lf 15435874348) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804116066455) (lf 9372081014206750490710) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 6789194535126662774806) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940559) (lf 13825064965) (lf 14026940559) (lf 14026940559)) (node (lf 136901614280857) (lf 8855446057362144362542) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709622460577) (lf 1022418280818081818) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326223) (lf 103365099356196) (lf 3326223) (lf 3326223))) (node (node (lf 837756402512576650) (lf 1135043454465704056) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11953832472922519257092) (lf 963872580610654266) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136904835899593) (lf 6936642381429482881036) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440975) (lf 127556637229126) (lf 3440975) (lf 3440975))) (node (node (lf 1026919682362613892) (lf 16107421808) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1695823) (lf 1135039055815114828) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 96766553096206) (lf 16040714415) (lf 16040714415)) (lf 3441023))) (node (node (node (lf 1384601) (lf 98961147199493) (lf 1384601) (lf 1384601)) (node (lf 1466419) (lf 1144040757645852716) (lf 1466419) (lf 1466419)) (node (lf 123709622509721) (lf 9372026979807314968678) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905641238745) (lf 7969714100451206758426) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013723795) (lf 14362402902) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 8855274923874838855732) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280612) (lf 15235022880) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375405) (lf 8560118009296671146032) (lf 3375405) (lf 3375405))) (node (node (lf 6241624097) (lf 810743601041932334) (lf 6241624097) (lf 6241624097)) (node (lf 127008023109831) (lf 131953878499386) (lf 127008023109831) (lf 127008023109831)) (node (lf 909355) (lf 693631314737446924) (lf 909355) (lf 909355)) (lf 3514795)) (node (node (lf 3288670245) (lf 1035953269224816740) (lf 3288670245) (lf 3288670245)) (node (lf 8781587041621250719886) (lf 8412724217184495861838) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1085498367919587536) (lf 5903633724897170210836) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 102265185689658))))) (node (node (node (node (node (lf 155653) (lf 1294469) (lf 155653) (lf 155653)) (node (lf 7046897705) (lf 1144046257351671920) (lf 7046897705) (lf 7046897705)) (node (lf 53331750412365) (lf 9371981930616901648462) (lf 53331750412365) (lf 53331750412365)) (node (lf 1085497268139327664) (lf 6789095454835348815892) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1812062219) (lf 12080685108) (lf 1812062219) (lf 1812062219)) (node (lf 12148170915) (lf 1144052852273938476) (lf 12148170915) (lf 12148170915)) (node (lf 1117015867454570696) (lf 1022395190134030348) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1121531563521933496) (lf 96767358402586) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10182836929063844724740) (lf 15301910628) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723570860077) (lf 963869282075770932) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307766132901) (lf 1044959919126413348) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359023) (lf 108863462883376) (lf 3359023) (lf 3359023))) (node (node (lf 10478164998020239933452) (lf 963865988372807726) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 8486466157489704943750) (lf 8855401027962940342330) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941731) (lf 7674566187574735667212) (lf 1941731) (lf 1941731)) (lf 3506533))) (node (node (node (lf 1597579) (lf 98959536521221) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 963869282075574316) (lf 12550758563) (lf 12550758563)) (node (lf 1008921229322158224) (lf 138553498501216) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023603) (lf 7305649324896429572116) (lf 2023603) (lf 2023603))) (node (node (lf 9463480452) (lf 102263507484730) (lf 9463480452) (lf 9463480452)) (node (lf 103915996995749) (lf 8855274920576303972398) (lf 103915996995749) (lf 103915996995749)) (node (lf 8389402717) (lf 1022425976594284558) (lf 8389402717) (lf 8389402717)) (node (lf 139104597410012) (lf 91270202834976) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 1677910037) (lf 17046741118) (lf 1677910037) (lf 1677910037)) (node (lf 2089119) (lf 123157382692916) (lf 2089119) (lf 2089119)) (node (lf 131407143297191) (lf 1044959920737026108) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178809) (lf 891816086621175868) (lf 3178809) (lf 3178809))) (node (node (lf 10805829785) (lf 12483543098) (lf 10805829785) (lf 10805829785)) (node (lf 14027399365) (lf 1026933971449659468) (lf 14027399365) (lf 14027399365)) (node (lf 7315693645) (lf 8117414146134136815628) (lf 7315693645) (lf 7315693645)) (lf 3457393))) (node (node (node (lf 581639) (lf 126452763508780) (lf 581639) (lf 581639)) (node (lf 11142328842320922066958) (lf 123151745384492) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 52232775720983) (lf 139654889193596) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980549813) (lf 114359142055956) (lf 16980549813) (lf 16980549813))) (node (node (lf 3288473615) (lf 113258623778892) (lf 3288473615) (lf 3288473615)) (node (lf 1396180759429398550) (lf 123156980039726) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 53332555800657) (lf 1022413882503069718) (lf 53332555800657) (lf 53332555800657)) (node (lf 3547567) (lf 118757993938976) (lf 3547567) (lf 3547567))) (node (node (lf 14563877013) (lf 1117018059967332359) (lf 14563877013) (lf 14563877013)) (node (lf 1597507) (lf 9371972909123995729972) (lf 1597507) (lf 1597507)) (node (lf 132506789404901) (lf 127558583386206) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211591) (lf 936856480941473860) (lf 3211591) (lf 3211591))) (node (node (lf 8338730055520019054755) (lf 963883580558852174) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 1080981565829988428) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735119) (lf 7305586271203111387150) (lf 8523735119) (lf 8523735119)) (lf 3219847))) (node (node (node (lf 1187975) (lf 11677319173) (lf 1187975) (lf 1187975)) (node (lf 11215841098488869093392) (lf 1008923970718318636) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1108004270018969750) (lf 9298240000213807661152) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16712130775) (lf 7305757412386998288406) (lf 16712130775) (lf 16712130775))) (node (node (lf 14027071633) (lf 1026933973664432206) (lf 14027071633) (lf 14027071633)) (node (lf 11585104750433446281258) (lf 9371981913024715604014) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 123709555343520) (lf 1022408385615937568) (lf 123709555343520) (lf 123709555343520)) (node (lf 3211543) (lf 8560081975002093977638) (lf 3211543) (lf 3211543))) (node (node (lf 1812111373) (lf 102265185058860) (lf 1812111373) (lf 1812111373)) (node (lf 125357547602052) (lf 1135009369000869946) (lf 125357547602052) (lf 125357547602052)) (node (lf 9150666052579048063144) (lf 8117234002149041668108) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424599) (lf 127557308317776) (lf 3424599) (lf 3424599))) (node (node (lf 127005338427555) (lf 1026938373388664918) (lf 127005338427555) (lf 127005338427555)) (node (lf 52232104501263) (lf 117661569302606) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488510992432) (lf 103363622961166) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 1089543)))) (node (node (node (node (lf 548883) (lf 117658348478550) (lf 548883) (lf 548883)) (node (lf 15637749927) (lf 837765192095219756) (lf 15637749927) (lf 15637749927)) (node (lf 62127843418129) (lf 9372062995410194464846) (lf 62127843418129) (lf 62127843418129)) (node (lf 958515) (lf 693635712783958036) (lf 958515) (lf 958515))) (node (node (lf 11476770955) (lf 1026919677798285317) (lf 11476770955) (lf 11476770955)) (node (lf 837768498751226002) (lf 98967723868206) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9150593986187843141784) (lf 1022405085738827788) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1121530463204868280) (lf 846761398649716762) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 98966046916740) (lf 15436144742) (lf 98966046916740) (lf 98966046916740)) (node (lf 8389107765) (lf 1080962874132234292) (lf 8389107765) (lf 8389107765)) (node (lf 9003074085041039229092) (lf 1022435873809694758) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522863) (lf 11811930160) (lf 3522863) (lf 3522863))) (node (node (lf 88521357615247) (lf 837768497341087796) (lf 88521357615247) (lf 88521357615247)) (node (lf 5973286983) (lf 8855446063959214129210) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 87970325725196) (lf 1958091) (lf 1958091)) (lf 3424615))) (node (node (node (lf 7158066364012550996100) (lf 102263507337260) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 102259682132012) (lf 33538393350181) (lf 33538393350181)) (node (lf 1080987069898621072) (lf 136354743648356) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1108019663920054450) (lf 7674674278363839266836) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 9961593089371192508422) (lf 12483354682) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 101716973625493) (lf 11677564974) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690001999) (lf 1022401787740766228) (lf 53332690001999) (lf 53332690001999)) (node (lf 1139544861982818492) (lf 101165807632416) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 2214797333) (lf 1026938371845161046) (lf 2214797333) (lf 2214797333)) (node (lf 139650460401822) (lf 136351522422836) (lf 139650460401822) (lf 139650460401822)) (node (lf 9076843046387410583718) (lf 124807858077766) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359035) (lf 8117540273311982485564) (lf 3359035) (lf 3359035))) (node (node (lf 15100813471) (lf 1080966175754420282) (lf 15100813471) (lf 15100813471)) (node (lf 15638077641) (lf 1135020364117164108) (lf 15638077641) (lf 15638077641)) (node (lf 7315497005) (lf 891789698342109196) (lf 7315497005) (lf 7315497005)) (lf 3391859))) (node (node (node (lf 1630343) (lf 136348502523948) (lf 1630343) (lf 1630343)) (node (lf 97318524477583) (lf 138546787221548) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511432038939215151174) (lf 8486529212276024311894) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523817079) (lf 9932881940) (lf 8523817079) (lf 8523817079))) (node (node (lf 5435957261) (lf 125351037075461) (lf 5435957261) (lf 5435957261)) (node (lf 8120639541) (lf 136351119769646) (lf 8120639541) (lf 8120639541)) (node (lf 12986944728738600517712) (lf 1022435872735952918) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227913) (lf 127554087092256) (lf 3227913) (lf 3227913))) (node (node (lf 7969822190145161576596) (lf 1135033558861054054) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13624713411) (lf 9150666023434607001652) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404873) (lf 6493893502061884063756) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342667) (lf 120959433146436) (lf 3342667) (lf 3342667))) (node (node (lf 99517145063587) (lf 1117005967889727566) (lf 99517145063587) (lf 99517145063587)) (node (lf 51132458639373) (lf 1144037459110920268) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114734831) (lf 7674566188674247294990) (lf 17114734831) (lf 17114734831)) (lf 3441021))) (node (node (node (lf 1187973) (lf 1080959575597105157) (lf 1187973) (lf 1187973)) (node (lf 132503030849705) (lf 1144031961552699436) (lf 132503030849705) (lf 132503030849705)) (node (lf 53332287348761) (lf 9371981942711529554020) (lf 53332287348761) (lf 53332287348761)) (node (lf 2039929) (lf 846759199626461206) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 1117005966346223694) (lf 1543675923) (lf 1543675923)) (node (lf 12685107379) (lf 9372062977818008420398) (lf 12685107379) (lf 12685107379)) (node (lf 1876195) (lf 1022424878290599968) (lf 1876195) (lf 1876195)) (node (lf 3326231) (lf 7305757421183091310630) (lf 3326231) (lf 3326231))) (node (node (lf 6241345549) (lf 117658348077100) (lf 6241345549) (lf 6241345549)) (node (lf 56630687948871) (lf 8265069188806141919290) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150666052578913616040) (lf 82472767504396) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3342681) (lf 14764720220) (lf 3342681) (lf 3342681))) (node (node (lf 1035923583082487942) (lf 1135024764445753430) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912858300559) (lf 131955220676686) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192074449) (lf 107761669537806) (lf 132507192074449) (lf 132507192074449)) (lf 10604306476)))) (node (node (node (node (lf 1335429) (lf 126454441484390) (lf 1335429) (lf 1335429)) (node (lf 12416589993) (lf 1008901980485435436) (lf 12416589993) (lf 12416589993)) (node (lf 123709085573321) (lf 126458199326806) (lf 123709085573321) (lf 123709085573321)) (node (lf 811059) (lf 6936696429023057936404) (lf 811059) (lf 811059))) (node (node (lf 13624270987) (lf 1080962874132037637) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 9297969756748374245422) (lf 31339638464533) (lf 31339638464533)) (node (lf 14765670602) (lf 1022425976460066828) (lf 14765670602) (lf 14765670602)) (node (lf 2072701) (lf 118757591285786) (lf 2072701) (lf 2072701))) (node (node (lf 118207768879251) (lf 16644087928) (lf 118207768879251) (lf 118207768879251)) (node (lf 139100906021045) (lf 113261777895476) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892455) (lf 1022425978875985968) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 118759604551736) (lf 3375413) (lf 3375413))) (node (node (lf 10805829775) (lf 963869286907691060) (lf 10805829775) (lf 10805829775)) (node (lf 7047028805) (lf 9371972912422530613306) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 90169349013516) (lf 1663147) (lf 1663147)) (lf 3359083))) (node (node (node (lf 565253) (lf 113254932512773) (lf 565253) (lf 565253)) (node (lf 90673421238059478307651620) (lf 1008908577555300396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134467) (lf 136354877866086) (lf 14430134467) (lf 14430134467)) (node (lf 8121131061) (lf 7674692292762348781588) (lf 8121131061) (lf 8121131061))) (node (node (lf 6420178585566483398790) (lf 1035930177802911802) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 6936804533563976614036) (lf 1135002771931103278) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1576312652513853518) (lf 1022418280415428628) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 1720444884832141406) (lf 7305793446681575456800) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 5972959257) (lf 1144031962157006934) (lf 5972959257) (lf 5972959257)) (node (lf 1515697) (lf 9298122882434240004148) (lf 1515697) (lf 1515697)) (node (lf 66527500755045) (lf 1044959922079203408) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506491) (lf 120958896275516) (lf 3506491) (lf 3506491))) (node (node (lf 1335331) (lf 113260301500492) (lf 1335331) (lf 1335331)) (node (lf 12175202411205714526218) (lf 15301640268) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1957999) (lf 118756651761676) (lf 1957999) (lf 1957999)) (lf 3252619))) (node (node (node (lf 139269) (lf 139646903238700) (lf 139269) (lf 139269)) (node (lf 11745419407) (lf 14362001452) (lf 11745419407) (lf 11745419407)) (node (lf 119311441649815) (lf 9298239994716249522262) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 7305631311597431685142) (lf 8523800679) (lf 8523800679))) (node (node (lf 9731956877) (lf 138547525812300) (lf 9731956877) (lf 9731956877)) (node (lf 12416622745) (lf 9298122879135705120814) (lf 12416622745) (lf 12416622745)) (node (lf 123709890961617) (lf 1022405086678351898) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162383) (lf 91270471270436) (lf 3162383) (lf 3162383))) (node (node (lf 12550660251) (lf 1135039056419192944) (lf 12550660251) (lf 12550660251)) (node (lf 8338874188302428700867) (lf 9372080995515052818484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136905372803301) (lf 5903624713299868942348) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457357) (lf 972886377472131142) (lf 3457357) (lf 3457357))) (node (node (lf 1026913085091496068) (lf 15033679968) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100344827939109294114947084) (lf 1135032458745249868) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911055) (lf 90169483231246) (lf 16040911055) (lf 16040911055)) (lf 3359103))) (node (node (node (lf 1253521) (lf 1144009971924451374) (lf 1253521) (lf 1253521)) (node (lf 16174686377) (lf 1144039658134208556) (lf 16174686377) (lf 16174686377)) (node (lf 103972048137830297584074776) (lf 9372063007504822370404) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466033208) (lf 10067099670) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12013707411) (lf 14362001413) (lf 12013707411) (lf 12013707411)) (node (lf 12550824091) (lf 102266661453876) (lf 12550824091) (lf 12550824091)) (node (lf 1876069) (lf 1022438072430329888) (lf 1876069) (lf 1876069)) (node (lf 3277089) (lf 120957419880486) (lf 3277089) (lf 3277089))) (node (node (lf 6241394709) (lf 136350046027820) (lf 6241394709) (lf 6241394709)) (node (lf 118211393151171) (lf 123157785346106) (lf 118211393151171) (lf 118211393151171)) (node (lf 892971) (lf 6936669403027247153164) (lf 892971) (lf 892971)) (lf 3375457)) (node (node (lf 3288670247) (lf 1080987066475348064) (lf 3288670247) (lf 3288670247)) (node (lf 131405532684431) (lf 9150548944137946316878) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057856689) (lf 120955809267726) (lf 132507057856689) (lf 132507057856689)) (lf 98966650789940)))) (node (node (node (node (lf 1335431) (lf 138549069406332) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 837768490630152236) (lf 1400875) (lf 1400875)) (node (lf 132505178595473) (lf 139652339056726) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007251) (lf 720657310548230164) (lf 2007251) (lf 2007251))) (node (node (lf 1155085) (lf 1144013269854748677) (lf 1155085) (lf 1155085)) (node (lf 93091568025196665124454420) (lf 102266258800686) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14094516378) (lf 15234859020) (lf 14094516378) (lf 14094516378)) (node (lf 14020088513050138345532) (lf 127553684439066) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7895918115861830975622) (lf 16912523388) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1532063) (lf 9150512901047276126260) (lf 1532063) (lf 1532063)) (node (lf 108203214782563297027211302) (lf 1022420481854636088) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408183) (lf 7674728343549600366652) (lf 3408183) (lf 3408183))) (node (node (lf 10671546511) (lf 1135006072748081204) (lf 10671546511) (lf 10671546511)) (node (lf 13490512069) (lf 9372062984415078187066) (lf 13490512069) (lf 13490512069)) (node (lf 8389533805) (lf 7674674273965792755724) (lf 8389533805) (lf 8389533805)) (lf 3285391))) (node (node (node (lf 1613957) (lf 1105964) (lf 1613957) (lf 1613957)) (node (lf 1433647) (lf 1144016568389681196) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 138554572243056) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 7305793440084505690132) (lf 16980582645) (lf 16980582645))) (node (node (lf 7600842271574514024582) (lf 1135009369000722437) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9002857884217955877012) (lf 8486430111093989425198) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332690051105) (lf 1022401787874983958) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195139) (lf 891800693458386976) (lf 3195139) (lf 3195139))) (node (node (lf 12416393367) (lf 1035953267547095140) (lf 12416393367) (lf 12416393367)) (node (lf 12685090977) (lf 9371954894725486215220) (lf 12685090977) (lf 12685090977)) (node (lf 66528037642341) (lf 124809066037336) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195205) (lf 7674737355146901635140) (lf 3195205) (lf 3195205))) (node (node (lf 12013838499) (lf 126454441230412) (lf 12013838499) (lf 12013838499)) (node (lf 1663171) (lf 16912449612) (lf 1663171) (lf 1663171)) (node (lf 7584210991) (lf 127552744914956) (lf 7584210991) (lf 7584210991)) (lf 3449251))) (node (node (node (lf 335889) (lf 837765192095219717) (lf 335889) (lf 335889)) (node (lf 26941189365777) (lf 16107044908) (lf 26941189365777) (lf 26941189365777)) (node (lf 1108004270019068102) (lf 8486529217773582450784) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 974951) (lf 96767089967126) (lf 974951) (lf 974951))) (node (node (lf 10805715085) (lf 13825515598) (lf 10805715085) (lf 10805715085)) (node (lf 16711622825) (lf 9298167915131978907694) (lf 16711622825) (lf 16711622825)) (node (lf 123709823844560) (lf 1022420479841370138) (lf 123709823844560) (lf 123709823844560)) (node (lf 3195157) (lf 107763145932836) (lf 3195157) (lf 3195157))) (node (node (lf 2214813717) (lf 1135043454599921784) (lf 2214813717) (lf 2214813717)) (node (lf 11953940559313576148996) (lf 1008908577555447866) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835899561) (lf 7231790286609372577804) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457359) (lf 8560262142076933308496) (lf 3457359) (lf 3457359))) (node (node (lf 1368103) (lf 16644292728) (lf 1368103) (lf 1368103)) (node (lf 52232238784583) (lf 1144046255204073548) (lf 52232238784583) (lf 52232238784583)) (node (lf 9372026984762097385646) (lf 101164599672846) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3473791))) (node (node (node (lf 1646745) (lf 98964972601396) (lf 1646745) (lf 1646745)) (node (lf 434227) (lf 1135039055815114796) (lf 434227) (lf 434227)) (node (lf 136903762043081) (lf 9298276032309361573990) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905641238713) (lf 8117288053041151606810) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161207443) (lf 15033171973) (lf 14161207443) (lf 14161207443)) (node (lf 33539064504365) (lf 9297996781644673400884) (lf 33539064504365) (lf 33539064504365)) (node (lf 107598382910851810972958756) (lf 1022408385884373028) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3440941) (lf 101166881374256) (lf 3440941) (lf 3440941))) (node (node (lf 4093812749) (lf 837765198806204462) (lf 4093812749) (lf 4093812749)) (node (lf 7896134315035445444742) (lf 136351925076026) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811051) (lf 8559982881516640485388) (lf 811051) (lf 811051)) (lf 3375461)) (node (node (lf 3825541157) (lf 1117018062517633124) (lf 3825541157) (lf 3825541157)) (node (lf 1071971074416656526) (lf 8486511193479468286030) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1085498367919587504) (lf 6789077440436839301140) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 10604306508))))) (node (node (node (node (node (lf 155655) (lf 1294471) (lf 155655) (lf 155655)) (node (lf 11342766245) (lf 1135043456143425656) (lf 11342766245) (lf 11342766245)) (node (lf 62127843434573) (lf 9298239990318203011150) (lf 62127843434573) (lf 62127843434573)) (node (lf 974965) (lf 6936669407425293664276) (lf 974965) (lf 974965))) (node (node (lf 5033385995) (lf 12080021511) (lf 5033385995) (lf 5033385995)) (node (lf 12148170899) (lf 6862999539014284247086) (lf 12148170899) (lf 12148170899)) (node (lf 1008925627905540248) (lf 1022398488668962828) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1121531563521802424) (lf 8117396139432208695322) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 810731505810817156) (lf 15301640199) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8389107771) (lf 1008905279020564532) (lf 8389107771) (lf 8389107771)) (node (lf 134705812644037) (lf 15235055652) (lf 134705812644037) (lf 134705812644037)) (node (lf 3408175) (lf 114361021104176) (lf 3408175) (lf 3408175))) (node (node (lf 10478164998019837231116) (lf 1008901984646594606) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 1646665) (lf 9150548933142830039098) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 7969714092754625363980) (lf 1941707) (lf 1941707)) (lf 3539301))) (node (node (node (lf 1335443) (lf 98964972404780) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 1080962874132037676) (lf 12550758539) (lf 12550758539)) (node (lf 1080978823360086160) (lf 139653010145376) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1859795) (lf 90169885884436) (lf 1859795) (lf 1859795))) (node (node (lf 9664831620) (lf 927843786880041018) (lf 9664831620) (lf 9664831620)) (node (lf 99517816152213) (lf 9297996778346138517550) (lf 99517816152213) (lf 99517816152213)) (node (lf 8389369933) (lf 1022431474152505358) (lf 8389369933) (lf 8389369933)) (node (lf 139104597409980) (lf 7674638256163890004000) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 2214797335) (lf 17046683655) (lf 2214797335) (lf 2214797335)) (node (lf 12550791327) (lf 125356405981236) (lf 12550791327) (lf 12550791327)) (node (lf 135805189808295) (lf 15235252284) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227961) (lf 108864268189756) (lf 3227961) (lf 3227961))) (node (node (lf 123705863954585) (lf 963872585442574394) (lf 123705863954585) (lf 123705863954585)) (node (lf 14564270277) (lf 1035941170838618188) (lf 14564270277) (lf 14564270277)) (node (lf 7315693613) (lf 846753702068322316) (lf 7315693613) (lf 7315693613)) (lf 3482023))) (node (node (node (lf 1171591) (lf 126452897726508) (lf 1171591) (lf 1171591)) (node (lf 97318524510375) (lf 126450682921004) (lf 97318524510375) (lf 97318524510375)) (node (lf 48934106488855) (lf 8486511197877514797142) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547829) (lf 118757188632596) (lf 16443547829) (lf 16443547829))) (node (node (lf 5435957263) (lf 622597) (lf 5435957263) (lf 5435957263)) (node (lf 1396180759026647062) (lf 125356003328046) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 53332555800609) (lf 1022420479572934678) (lf 53332555800609) (lf 53332555800609)) (node (lf 3383707) (lf 990879885260718112) (lf 3383707) (lf 3383707))) (node (node (lf 12416458905) (lf 1135032459349426276) (lf 12416458905) (lf 12416458905)) (node (lf 4765294659) (lf 8855473082258443518004) (lf 4765294659) (lf 4765294659)) (node (lf 136904835916005) (lf 1859678) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227975) (lf 8560226106682844512324) (lf 3227975) (lf 3227975))) (node (node (lf 1351717) (lf 1008919576832639054) (lf 1351717) (lf 1351717)) (node (lf 51132727140421) (lf 1135024762163740748) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735087) (lf 82472901722126) (lf 8523735087) (lf 8523735087)) (lf 3375485))) (node (node (node (lf 1253511) (lf 11678031918) (lf 1253511) (lf 1253511)) (node (lf 11216124826914795094032) (lf 1080981565829988396) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108003719927611542) (lf 9372026976508780085344) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114783975) (lf 7674692293861860409366) (lf 17114783975) (lf 17114783975))) (node (node (lf 14027202705) (lf 1035941173053407310) (lf 14027202705) (lf 14027202705)) (node (lf 11585104750433446281242) (lf 9298239972726016966702) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1013430876934635680) (lf 1022413883174158368) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3227927) (lf 96768163708966) (lf 3227927) (lf 3227927))) (node (node (lf 4093861909) (lf 10603823148) (lf 4093861909) (lf 4093861909)) (node (lf 125357748953220) (lf 1144016568389828666) (lf 125357748953220) (lf 125357748953220)) (node (lf 8855486620552901755048) (lf 666609716973174796) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178841) (lf 120960775323736) (lf 3178841) (lf 3178841))) (node (node (lf 783718705347707014) (lf 1035945572643422294) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 100949364644900102929465414) (lf 123159127523406) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 111225344864161882050265136) (lf 7305793436785970806798) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 136348368306183)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125354929586181) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 95662612267052) (lf 11879653541) (lf 11879653541)) (node (lf 101553310987325458780586000) (lf 9372081009808703979598) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 8559982885914686996500) (lf 974947) (lf 974947))) (node (node (lf 13624254603) (lf 1026919680013271092) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 7896017207143898185774) (lf 1482805) (lf 1482805)) (node (lf 1117015867454455960) (lf 1022407284762116108) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1024123) (lf 103364428267546) (lf 1024123) (lf 1024123))) (node (node (lf 98966248267908) (lf 16107044869) (lf 98966248267908) (lf 98966248267908)) (node (lf 8389107757) (lf 1116991671688069172) (lf 8389107757) (lf 8389107757)) (node (lf 8707908163813707907236) (lf 1044959919260631078) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178801) (lf 127555160834096) (lf 3178801) (lf 3178801))) (node (node (lf 10805829787) (lf 98966650322996) (lf 10805829787) (lf 10805829787)) (node (lf 7047028807) (lf 9298167921729048674362) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 6125057699778824273932) (lf 1958059) (lf 1958059)) (lf 3457383))) (node (node (node (lf 106501) (lf 102263641554988) (lf 106501) (lf 106501)) (node (lf 26941055082509) (lf 927843783054671916) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 138553766936676) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 7969822183543728963604) (lf 2007157) (lf 2007157))) (node (node (lf 96216999387275) (lf 1008908577555300357) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702591025317) (lf 963865983540887598) (lf 134702591025317) (lf 134702591025317)) (node (lf 69825498701911) (lf 1022405086275698708) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089087) (lf 8117414157129253093408) (lf 2089087) (lf 2089087))) (node (node (lf 3825410069) (lf 1035945571099918422) (lf 3825410069) (lf 3825410069)) (node (lf 1548473) (lf 138550545711156) (lf 1548473) (lf 1548473)) (node (lf 9076870067985174806694) (lf 15235334214) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391803) (lf 972880879913992252) (lf 3391803) (lf 3391803))) (node (node (lf 15100813465) (lf 1116994972773449786) (lf 15100813465) (lf 15100813465)) (node (lf 15638143177) (lf 1144027563506122828) (lf 15638143177) (lf 15638143177)) (node (lf 16175177957) (lf 108861046964236) (lf 16175177957) (lf 16175177957)) (lf 3424627))) (node (node (node (lf 139271) (lf 138546786959365) (lf 139271) (lf 139271)) (node (lf 11879702671) (lf 139646433067052) (lf 11879702671) (lf 11879702671)) (node (lf 119311441748167) (lf 9298185951520720978006) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147495) (lf 127553281785876) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288604689) (lf 126452763508812) (lf 3288604689) (lf 3288604689)) (node (lf 66524279119913) (lf 138550143057966) (lf 66524279119913) (lf 66524279119913)) (node (lf 106389051217826615441096736) (lf 1022438071759241238) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3260681) (lf 6936723459416915230756) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 1135033558995271782) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 9298239976024551850036) (lf 14161584323) (lf 14161584323)) (node (lf 132506789404841) (lf 7674485122781442850828) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375437) (lf 13154107460) (lf 3375437) (lf 3375437))) (node (node (lf 125905424130211) (lf 1135020366399242318) (lf 125905424130211) (lf 125905424130211)) (node (lf 100344827939109294114947140) (lf 1035953265466703948) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194319) (lf 720654012013346830) (lf 16175194319) (lf 16175194319)) (lf 3473789))) (node (node (node (lf 1253509) (lf 1135002771930857479) (lf 1253509) (lf 1253509)) (node (lf 11879702673) (lf 1135030259721961516) (lf 11879702673) (lf 11879702673)) (node (lf 66526426882073) (lf 9298240002412830916708) (lf 66526426882073) (lf 66526426882073)) (node (lf 66527500640313) (lf 103364159832086) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1812127763) (lf 1135020364855738446) (lf 1812127763) (lf 1812127763)) (node (lf 12685107355) (lf 9372080992216517935150) (lf 12685107355) (lf 12685107355)) (node (lf 1892579) (lf 1022425977802244128) (lf 1892579) (lf 1892579)) (node (lf 3490077) (lf 103365233573926) (lf 3490077) (lf 3490077))) (node (node (lf 6241624091) (lf 123155906297900) (lf 6241624091) (lf 6241624091)) (node (lf 98530627489893313900199942) (lf 8855364999165921312826) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909421) (lf 5903651734897633214476) (lf 909421) (lf 909421)) (node (lf 3244383) (lf 127558113624156) (lf 3244383) (lf 3244383))) (node (node (lf 1035923583015338118) (lf 1144031963700510806) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405666967751) (lf 136353267253326) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192074417) (lf 108861181181966) (lf 132507192074417) (lf 132507192074417)) (lf 95668115906606)))) (node (node (node (node (lf 1597573) (lf 126454441500774) (lf 1597573) (lf 1597573)) (node (lf 15637815465) (lf 1080959575597105196) (lf 15637815465) (lf 15637815465)) (node (lf 132505178595529) (lf 131955757547606) (lf 132505178595529) (lf 132505178595529)) (node (lf 111830139851395718072385586) (lf 7674566191972782178324) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11476885643) (lf 1080962875541815348) (lf 11476885643) (lf 11476885643)) (node (lf 33538661720085) (lf 9371756733043346669614) (lf 33538661720085) (lf 33538661720085)) (node (lf 14765670554) (lf 1022431474018287628) (lf 14765670554) (lf 14765670554)) (node (lf 14020088513050675347548) (lf 990876586725834778) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 118208171548823) (lf 16643981319) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091061) (lf 7896134304032744914996) (lf 16980091061) (lf 16980091061)) (node (lf 57731273252903) (lf 1022431476434206768) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424565) (lf 120958627840056) (lf 3424565) (lf 3424565))) (node (node (lf 87421577519247) (lf 1008905283181477940) (lf 87421577519247) (lf 87421577519247)) (node (lf 5973352521) (lf 9298239979323086733370) (lf 5973352521) (lf 5973352521)) (node (lf 1071986468854513834) (lf 6936768482219049484300) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3391851))) (node (node (node (lf 1155205) (lf 113258757996588) (lf 1155205) (lf 1155205)) (node (lf 90673421184014633310388236) (lf 1080966172666970156) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14430134419) (lf 138553901154406) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 8117414150532183326740) (lf 8389566565) (lf 8389566565))) (node (node (lf 7600770206283894702214) (lf 1080966172666970117) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9002857885867424759972) (lf 1144009971320061998) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1843297) (lf 1022420479438716948) (lf 1843297) (lf 1843297)) (node (lf 1720444884832075870) (lf 7674728328156437577760) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 5973155865) (lf 1026943867054456837) (lf 5973155865) (lf 5973155865)) (node (lf 1515681) (lf 9371909858729212428340) (lf 1515681) (lf 1515681)) (node (lf 57731273498697) (lf 13959454800) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522875) (lf 1044938474623057980) (lf 3522875) (lf 3522875))) (node (node (lf 2885984291) (lf 1294412) (lf 2885984291) (lf 2885984291)) (node (lf 13893198019) (lf 15435874380) (lf 13893198019) (lf 13893198019)) (node (lf 7584211047) (lf 990868890144440332) (lf 7584211047) (lf 7584211047)) (lf 3375481))) (node (node (node (lf 335877) (lf 139647037456428) (lf 335877) (lf 335877)) (node (lf 8781442908838841073806) (lf 15033172012) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804250415255) (lf 9298276023513268551766) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800663) (lf 7674566193072293806102) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805715087) (lf 139646433067013) (lf 10805715087) (lf 10805715087)) (node (lf 16711622837) (lf 8412724199592309817390) (lf 16711622837) (lf 16711622837)) (node (lf 123709890961569) (lf 1022408385213284378) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244303) (lf 96768029491236) (lf 3244303) (lf 3244303))) (node (node (lf 12550627475) (lf 1144046255204073477) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 927843783054819386) (lf 1613893) (lf 1613893)) (node (lf 132506789388489) (lf 6493920523659648335884) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490125) (lf 120959567364166) (lf 3490125) (lf 3490125))) (node (node (lf 8412526037914533249156) (lf 15302115428) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827939107644646129676) (lf 1117019159478976588) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911023) (lf 91268994875406) (lf 16040911023) (lf 16040911023)) (lf 3383707))) (node (node (node (lf 1384593) (lf 837768495663366196) (lf 1384593) (lf 1384593)) (node (lf 16174686353) (lf 1117019159478976556) (lf 16174686353) (lf 16174686353)) (node (lf 123709622509769) (lf 9372081021903331885156) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775456473) (lf 127553416003606) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14161191059) (lf 14362386518) (lf 14161191059) (lf 14161191059)) (node (lf 12550758555) (lf 7896044232040197341236) (lf 12550758555) (lf 12550758555)) (node (lf 57731139018789) (lf 124805307940896) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178789) (lf 11140841510) (lf 3178789) (lf 3178789))) (node (node (lf 4093911053) (lf 138549069316140) (lf 4093911053) (lf 4093911053)) (node (lf 127007486173379) (lf 125356808634426) (lf 127007486173379) (lf 127007486173379)) (node (lf 909411) (lf 7969687071156861091852) (lf 909411) (lf 909411)) (lf 3408225)) (node (node (lf 3825541159) (lf 1135030262003892320) (lf 3825541159) (lf 3825541159)) (node (lf 1071971074416656582) (lf 9298122896727891165262) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 132507057660081) (lf 9530228750) (lf 132507057660081) (lf 132507057660081)) (lf 98966650806324)))) (node (node (node (node (lf 1597575) (lf 139648580960261) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 98961147199532) (lf 3154485291) (lf 3154485291)) (node (lf 132506252353737) (lf 125359358771296) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007219) (lf 87970862596116) (lf 2007219) (lf 2007219))) (node (node (lf 5167521805) (lf 1144013270325116980) (lf 5167521805) (lf 5167521805)) (node (lf 103916265447603) (lf 7896044228741662457902) (lf 103916265447603) (lf 103916265447603)) (node (lf 1810525) (lf 1022405085873045518) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 6125057710773940551712) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 963853893275631750) (lf 16912449543) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 2089147) (lf 9298086853637220974644) (lf 2089147) (lf 2089147)) (node (lf 131407277777095) (lf 1022435875017654328) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424567) (lf 107764756545596) (lf 3424567) (lf 3424567))) (node (node (lf 720663361889681550) (lf 1144013272002838580) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 14027399367) (lf 9372080998813587701818) (lf 14027399367) (lf 14027399367)) (node (lf 7584194637) (lf 7969822179145682452492) (lf 7584194637) (lf 7584194637)) (lf 3375473))) (node (node (node (lf 122887) (lf 123151745122309) (lf 122887) (lf 122887)) (node (lf 26941189349391) (lf 113254932774956) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232775721043) (lf 139654083887216) (lf 52232775721043) (lf 52232775721043)) (node (lf 16712114405) (lf 107762072190996) (lf 16712114405) (lf 16712114405))) (node (node (lf 1187857) (lf 1135009369605242938) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 9298086850338686091310) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332690018385) (lf 1022405086409916438) (lf 53332690018385) (lf 53332690018385)) (node (lf 3416479) (lf 108862389141536) (lf 3416479) (lf 3416479))) (node (node (lf 14563877015) (lf 1080989262411497477) (lf 14563877015) (lf 14563877015)) (node (lf 12685025441) (lf 8486529193584326639668) (lf 12685025441) (lf 12685025441)) (node (lf 66527500738601) (lf 1044959922616074328) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227973) (lf 891820484667686980) (lf 3227973) (lf 3227973))) (node (node (lf 11476983971) (lf 131951999451212) (lf 11476983971) (lf 11476983971)) (node (lf 1663115) (lf 17046683724) (lf 1663115) (lf 1663115)) (node (lf 8523735143) (lf 666610816484802574) (lf 8523735143) (lf 8523735143)) (lf 3473785))) (node (node (node (lf 598033) (lf 837765197128482862) (lf 598033) (lf 598033)) (node (lf 62125695688749) (lf 16643981356) (lf 62125695688749) (lf 62125695688749)) (node (lf 972895731106496662) (lf 8855464099248444571744) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 974935) (lf 7674674279463350894614) (lf 974935) (lf 974935))) (node (node (lf 11879456909) (lf 13825531982) (lf 11879456909) (lf 11879456909)) (node (lf 16711622809) (lf 9371954891426951331886) (lf 16711622809) (lf 16711622809)) (node (lf 1013430876934635680) (lf 1022431474957811738) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3277077) (lf 114360215797796) (lf 3277077) (lf 3277077))) (node (node (lf 2214813709) (lf 1144052852877934716) (lf 2214813709) (lf 2214813709)) (node (lf 109964384813188) (lf 1026922976333365306) (lf 109964384813188) (lf 109964384813188)) (node (lf 136905372803273) (lf 7305577262904345001996) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178833) (lf 118761215164496) (lf 3178833) (lf 3178833))) (node (node (lf 6912548903) (lf 16912728188) (lf 6912548903) (lf 6912548903)) (node (lf 44535523106831) (lf 1135043453861691468) (lf 44535523106831) (lf 44535523106831)) (node (lf 1974385) (lf 7305757407988951777294) (lf 1974385) (lf 1974385)) (lf 3506559))) (node (node (node (lf 1646761) (lf 98965106819124) (lf 1646761) (lf 1646761)) (node (lf 3959857203) (lf 1144046255204073516) (lf 3959857203) (lf 3959857203)) (node (lf 136903762043033) (lf 9372063008604333998182) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905641107641) (lf 720660609083113498) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013756563) (lf 15033475168) (lf 12013756563) (lf 12013756563)) (node (lf 4094124085) (lf 9371783757939645825076) (lf 4094124085) (lf 4094124085)) (node (lf 107598678076771388835266596) (lf 1022413883442593828) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 846773493277622320) (lf 3457325) (lf 3457325))) (node (node (lf 6241296397) (lf 95668115439662) (lf 6241296397) (lf 6241296397)) (node (lf 8486430125394151096454) (lf 138550948364346) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 614443) (lf 84671790792716) (lf 614443) (lf 614443)) (lf 3391845)) (node (node (lf 7046766629) (lf 1144039660281905252) (lf 7046766629) (lf 7046766629)) (node (lf 1071971074416623758) (lf 8855446074954330406990) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8892402629997261095088) (lf 7305586274501646270484) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 113260301500421))))) (node (node (node (node (node (lf 548871) (lf 117658348077061) (lf 548871) (lf 548871)) (node (lf 11879653543) (lf 1144050655398183032) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192783) (lf 9372026966613175435342) (lf 62128917192783) (lf 62128917192783)) (node (lf 958563) (lf 7969687075554907602964) (lf 958563) (lf 958563))) (node (node (lf 9597722763) (lf 12080701492) (lf 9597722763) (lf 9597722763)) (node (lf 12550824099) (lf 810743595539005486) (lf 12550824099) (lf 12550824099)) (node (lf 1117015867454570648) (lf 1022399588180606988) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 9187586568371679461560) (lf 101165404979226) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 83572884127876) (lf 15435874309) (lf 83572884127876) (lf 83572884127876)) (node (lf 4094074925) (lf 1026919677798481972) (lf 4094074925) (lf 4094074925)) (node (lf 128108474179749) (lf 1022420480646676518) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440943) (lf 118759067680816) (lf 3440943) (lf 3440943))) (node (node (lf 10478164998020239884300) (lf 1035923582410866734) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 4899528773) (lf 9298122885732774887482) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 8117288045344570212364) (lf 1941675) (lf 1941675)) (lf 3359079))) (node (node (node (lf 1597587) (lf 98965106622508) (lf 1597587) (lf 1597587)) (node (lf 837765199679471754) (lf 1135006070465789996) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1080987069898670224) (lf 126459138850916) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1859763) (lf 7305658332095684329492) (lf 1859763) (lf 1859763))) (node (node (lf 1171471) (lf 12482723845) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 9371783754641110941742) (lf 103916265447589) (lf 103916265447589)) (node (lf 16980386013) (lf 1022435872199081998) (lf 16980386013) (lf 16980386013)) (node (lf 139104597278908) (lf 96767761055776) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 3825410071) (lf 17046757502) (lf 3825410071) (lf 3825410071)) (node (lf 17114292383) (lf 126455917625396) (lf 17114292383) (lf 17114292383)) (node (lf 9076870068535266394310) (lf 15235317828) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277113) (lf 936852082894962748) (lf 3277113) (lf 3277113))) (node (node (lf 10805829777) (lf 1008908581716361274) (lf 10805829777) (lf 10805829777)) (node (lf 15638012101) (lf 1080977167783411788) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 103363488743436) (lf 8389501005) (lf 8389501005)) (lf 3539313))) (node (node (node (lf 1237127) (lf 131948911886341) (lf 1237127) (lf 1237127)) (node (lf 97318524510351) (lf 131948912148524) (lf 97318524510351) (lf 97318524510351)) (node (lf 47834326425623) (lf 8855446079352376918102) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135043461982748852) (lf 990873288190951444) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 2214731789) (lf 1089612) (lf 2214731789) (lf 2214731789)) (node (lf 1515577) (lf 126455514972206) (lf 1515577) (lf 1515577)) (node (lf 53332555735073) (lf 1022425977131155478) (lf 53332555735073) (lf 53332555735073)) (node (lf 3178761) (lf 120957017227296) (lf 3178761) (lf 3178761))) (node (node (lf 14563942553) (lf 1144039658134208517) (lf 14563942553) (lf 14563942553)) (node (lf 5033746499) (lf 9150620987438333214772) (lf 5033746499) (lf 5033746499)) (node (lf 128108608659625) (lf 15571116136) (lf 128108608659625) (lf 128108608659625)) (node (lf 3260743) (lf 114362363281476) (lf 3260743) (lf 3260743))) (node (node (lf 55528894341157) (lf 1026933975342153806) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 1144031961552699468) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 84671925010446) (lf 7449731119) (lf 7449731119)) (lf 3391869))) (node (node (node (lf 1384583) (lf 11678048302) (lf 1384583) (lf 1384583)) (node (lf 11216124826914660876304) (lf 1117010363385823276) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1777753) (lf 9372081019704308629600) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 7969840199041750106134) (lf 17114783959) (lf 17114783959))) (node (node (lf 7674638256168252850316) (lf 1080977169192976462) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 94905178115550791936065562) (lf 9372026949020989390894) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 827491) (lf 1022418281220735008) (lf 827491) (lf 827491)) (node (lf 3277079) (lf 8560118003799113007142) (lf 3277079) (lf 3277079))) (node (node (lf 6241345557) (lf 113260301500460) (lf 6241345557) (lf 6241345557)) (node (lf 1630279) (lf 113262180548666) (lf 1630279) (lf 1630279)) (node (lf 9150634525732254580904) (lf 8559955859918876213260) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227993) (lf 14496284760) (lf 3227993) (lf 3227993))) (node (node (lf 8486285992611741450374) (lf 1080981568917209174) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929465358) (lf 125358150811726) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510795824) (lf 7674728318260832927758) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 138547525812229)))) (node (node (node (node (lf 1138821) (lf 125354929856612) (lf 1138821) (lf 1138821)) (node (lf 12416524453) (lf 11677319212) (lf 12416524453) (lf 12416524453)) (node (lf 101553901350691461298454544) (lf 123159664394326) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974899) (lf 84672327663636) (lf 974899) (lf 974899))) (node (node (lf 10403045515) (lf 1026919677798285319) (lf 10403045515) (lf 10403045515)) (node (lf 33538930286629) (lf 8412526041208705155118) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832787611) (lf 1022408384273760268) (lf 14832787611) (lf 14832787611)) (node (lf 1040507) (lf 108861986488346) (lf 1040507) (lf 1040507))) (node (node (lf 1237015) (lf 16107217008) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 1135006070465986612) (lf 12685107381) (lf 12685107381)) (node (lf 9003056068993060733092) (lf 15235072038) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260721) (lf 103366441533496) (lf 3260721) (lf 3260721))) (node (node (lf 88521357582479) (lf 927840489888661556) (lf 88521357582479) (lf 88521357582479)) (node (lf 5436416069) (lf 9371954898024021098554) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 6936714439023520940044) (lf 1859787) (lf 1859787)) (lf 3539303))) (node (node (node (lf 172037) (lf 5100634117) (lf 172037) (lf 172037)) (node (lf 33538393350157) (lf 12482723884) (lf 33538393350157) (lf 33538393350157)) (node (lf 5839151123) (lf 139653278580836) (lf 5839151123) (lf 5839151123)) (node (lf 8389599349) (lf 8117396136133673811988) (lf 8389599349) (lf 8389599349))) (node (node (lf 113810124972175) (lf 1026922976333217797) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702591025301) (lf 1008901980485681198) (lf 134702591025301) (lf 134702591025301)) (node (lf 69825498701903) (lf 1022407285298987028) (lf 69825498701903) (lf 69825498701903)) (node (lf 14093884496544902529118) (lf 846764697184600096) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5972893717) (lf 1117010364392734806) (lf 5972893717) (lf 5972893717)) (node (lf 1548465) (lf 139650057355316) (lf 1548465) (lf 1548465)) (node (lf 1908841) (lf 1022435876628267088) (lf 1908841) (lf 1908841)) (node (lf 3440955) (lf 118759872987196) (lf 3440955) (lf 3440955))) (node (node (lf 15100813457) (lf 1135009371282964538) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 14362001484) (lf 1663051) (lf 1663051)) (node (lf 16980517101) (lf 936825694615896076) (lf 16980517101) (lf 16980517101)) (lf 3473779))) (node (node (node (lf 204807) (lf 138547525812268) (lf 204807) (lf 204807)) (node (lf 11745452199) (lf 13825065004) (lf 11745452199) (lf 11745452199)) (node (lf 119311441748119) (lf 9150621006130030886998) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147479) (lf 7305604289999667413014) (lf 8121147479) (lf 8121147479))) (node (node (lf 5436088337) (lf 131948912148485) (lf 5436088337) (lf 5436088337)) (node (lf 11511308765289616048152) (lf 139649654702126) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12986944728738600452128) (lf 124804636852246) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293449) (lf 7305658340891777351716) (lf 3293449) (lf 3293449))) (node (node (lf 10671579283) (lf 1144040758250029158) (lf 10671579283) (lf 10671579283)) (node (lf 13624729795) (lf 9372026952319524274228) (lf 13624729795) (lf 13624729795)) (node (lf 136904835915977) (lf 639588119208902668) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391821) (lf 127556503011396) (lf 3391821) (lf 3391821))) (node (node (lf 125906229436579) (lf 1144027565653999694) (lf 125906229436579) (lf 125906229436579)) (node (lf 100344237589254090412032012) (lf 1080989262411497548) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194287) (lf 87970459942926) (lf 16175194287) (lf 16175194287)) (lf 3506557))) (node (node (node (lf 1384581) (lf 1135002772669693998) (lf 1384581) (lf 1384581)) (node (lf 16174686383) (lf 1144037459110920236) (lf 16174686383) (lf 16174686383)) (node (lf 12691792317210438467608) (lf 9372026978707803340900) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 13872496543863466164312) (lf 114359276273686) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10134659219) (lf 1144027563506122757) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648923) (lf 837768491838160948) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859779) (lf 1022431475360464928) (lf 1859779) (lf 1859779)) (node (lf 3178785) (lf 114360350015526) (lf 3178785) (lf 3178785))) (node (node (lf 2214764557) (lf 125354929586220) (lf 2214764557) (lf 2214764557)) (node (lf 98531217821732469624815622) (lf 9298086856935755857978) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893027) (lf 6493947545257412608012) (lf 893027) (lf 893027)) (node (lf 3277151) (lf 15570108510) (lf 3277151) (lf 3277151))) (node (node (lf 1384489) (lf 1026943870946803808) (lf 1384489) (lf 1384489)) (node (lf 114912858267791) (lf 138552290541646) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507191877809) (lf 114358739402766) (lf 132507191877809) (lf 132507191877809)) (lf 95668115922990)))) (node (node (node (node (lf 1138823) (lf 131951999451141) (lf 1138823) (lf 1138823)) (node (lf 15637881001) (lf 1135002771930857516) (lf 15637881001) (lf 15637881001)) (node (lf 132506252353743) (lf 136353804124246) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023669) (lf 7969714097152671875092) (lf 2023669) (lf 2023669))) (node (node (lf 13624369291) (lf 1135006071070359604) (lf 13624369291) (lf 13624369291)) (node (lf 93091568025198314593337380) (lf 837765193303277614) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14765605018) (lf 124803965763596) (lf 14765605018) (lf 14765605018)) (node (lf 14020088513050675347516) (lf 120956614574106) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 118208171532435) (lf 16644104312) (lf 118208171532435) (lf 118208171532435)) (node (lf 138551150198964) (lf 8486430114392524308532) (lf 138551150198964) (lf 138551150198964)) (node (lf 108203214782563847118798918) (lf 1022435874480783408) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473717) (lf 12348801080) (lf 3473717) (lf 3473717))) (node (node (lf 10671579287) (lf 1080962877219536948) (lf 10671579287) (lf 10671579287)) (node (lf 7047094345) (lf 9372026955618059157562) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 7674638245168773726220) (lf 1941613) (lf 1941613)) (lf 3457387))) (node (node (node (lf 1220741) (lf 360453) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651596) (lf 1116994970222805036) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728707) (lf 139653412798566) (lf 1728707) (lf 1728707)) (node (lf 8389566517) (lf 846758100114833428) (lf 8389566517) (lf 8389566517))) (node (node (lf 7600842263877932630150) (lf 1116994971095728186) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9002857885867424759956) (lf 113261375242286) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332690051161) (lf 124804502634516) (lf 53332690051161) (lf 53332690051161)) (node (lf 14093884496544902529118) (lf 107762877497376) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10268893333) (lf 1080987064931844192) (lf 10268893333) (lf 10268893333)) (node (lf 1450145) (lf 8412724202890844700724) (lf 1450145) (lf 1450145)) (node (lf 57731273498665) (lf 15235416144) (lf 57731273498665) (lf 57731273498665)) (node (lf 3350935) (lf 12617236540) (lf 3350935) (lf 3350935))) (node (node (lf 11208532131) (lf 117658348077132) (lf 11208532131) (lf 11208532131)) (node (lf 1695947) (lf 16107044940) (lf 1695947) (lf 1695947)) (node (lf 8523751535) (lf 120955675049996) (lf 8523751535) (lf 8523751535)) (lf 3408249))) (node (node (node (lf 598021) (lf 810743593928343557) (lf 598021) (lf 598021)) (node (lf 1450033) (lf 15301640236) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 9372062999808240975958) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040503) (lf 87970996813846) (lf 1040503) (lf 1040503))) (node (node (lf 11879456911) (lf 139646903238732) (lf 11879456911) (lf 11879456911)) (node (lf 136901614280873) (lf 8486511175887282241582) (lf 136901614280873) (lf 136901614280873)) (node (lf 123709890896033) (lf 1022413882771505178) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260687) (lf 101166076067876) (lf 3260687) (lf 3260687))) (node (node (lf 12550627467) (lf 1144046255808168048) (lf 12550627467) (lf 12550627467)) (node (lf 55530505183301) (lf 12482871354) (lf 55530505183301) (lf 55530505183301)) (node (lf 132506789388457) (lf 6789068428839538032652) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408207) (lf 13288325190) (lf 3408207) (lf 3408207))) (node (node (lf 1026919682161262724) (lf 15436333158) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100344827939109294114897932) (lf 1135033558256894028) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718415) (lf 7674638246268285353998) (lf 17114718415) (lf 17114718415)) (lf 3408255))) (node (node (node (lf 1646737) (lf 837768495797583924) (lf 1646737) (lf 1646737)) (node (lf 1080961229026295952) (lf 1135033558256893996) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 136904298930391) (lf 9298240003512342544486) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775325369) (lf 6936696432321592819738) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403111059) (lf 14362001415) (lf 10403111059) (lf 10403111059)) (node (lf 846779546229620890) (lf 8412553066105004310580) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 107598678076773038304280644) (lf 1044959918857977888) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195173) (lf 127554489745446) (lf 3195173) (lf 3195173))) (node (node (lf 6241394701) (lf 139648580960300) (lf 6241394701) (lf 6241394701)) (node (lf 127008023044291) (lf 126456320278586) (lf 127008023044291) (lf 127008023044291)) (node (lf 909387) (lf 8117261023746805940236) (lf 909387) (lf 909387)) (lf 3490145)) (node (node (lf 7046766631) (lf 1144037461258649696) (lf 7046766631) (lf 7046766631)) (node (lf 936862535504150670) (lf 9371909873022863589454) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132506789224625) (lf 127552879132686) (lf 132506789224625) (lf 132506789224625)) (lf 102265185673274)))) (node (node (node (node (lf 1204363) (lf 95666437472300) (lf 1204363) (lf 1204363)) (node (lf 3959791659) (lf 927840484519739436) (lf 3959791659) (lf 3959791659)) (node (lf 132506252353681) (lf 131956428636256) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023651) (lf 6125057704176870785044) (lf 2023651) (lf 2023651))) (node (node (lf 5167751181) (lf 1144013270459334708) (lf 5167751181) (lf 5167751181)) (node (lf 101716973740197) (lf 8264979110216524578862) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725987057741) (lf 1022413881966198798) (lf 68725987057741) (lf 68725987057741)) (node (lf 139104664395965) (lf 6936714450018637217824) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 963857191877664902) (lf 16912539772) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1433759) (lf 9371873829932193398836) (lf 1433759) (lf 1433759)) (node (lf 135805324288199) (lf 15235219512) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473719) (lf 7674737350748855124028) (lf 3473719) (lf 3473719))) (node (node (lf 1318945) (lf 102265185206330) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 13825065036) (lf 14564270279) (lf 14564270279)) (node (lf 7584194605) (lf 8117396131735627300876) (lf 7584194605) (lf 7584194605)) (lf 3408241))) (node (node (node (lf 188423) (lf 125351036813317) (lf 188423) (lf 188423)) (node (lf 26941189316623) (lf 622636) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106587159) (lf 138555109113976) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712114357) (lf 891794096388620308) (lf 16712114357) (lf 16712114357))) (node (node (lf 1140973581) (lf 1135009369739460666) (lf 1140973581) (lf 1140973581)) (node (lf 3825524759) (lf 9371873826633658515502) (lf 3825524759) (lf 3825524759)) (node (lf 53332690018337) (lf 1022407285433204758) (lf 53332690018337) (lf 53332690018337)) (node (lf 3482023) (lf 936836689732173856) (lf 3482023) (lf 3482023))) (node (node (lf 10805780629) (lf 1080989263820882020) (lf 10805780629) (lf 10805780629)) (node (lf 12416589985) (lf 8855464075059188760628) (lf 12416589985) (lf 12416589985)) (node (lf 66528037642281) (lf 15235481688) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260741) (lf 108864805060676) (lf 3260741) (lf 3260741))) (node (node (lf 12013854883) (lf 138549069316172) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 1008923970718318668) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927759) (lf 81373390077966) (lf 7449927759) (lf 7449927759)) (lf 3506553))) (node (node (node (lf 79791760605869320014184452) (lf 95662612267013) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 62125695672361) (lf 16912449580) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108004270019068054) (lf 9371972933313251541088) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17114800375) (lf 7969822184643240591382) (lf 17114800375) (lf 17114800375))) (node (node (lf 14026940557) (lf 963883579015348302) (lf 14026940557) (lf 14026940557)) (node (lf 1116994424494424216) (lf 9371972905825460846638) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123709823844512) (lf 15234973722) (lf 123709823844512) (lf 123709823844512)) (node (lf 3326229) (lf 120957285662756) (lf 3326229) (lf 3326229))) (node (node (lf 4093911067) (lf 95668115193900) (lf 4093911067) (lf 4093911067)) (node (lf 1026930679425286276) (lf 1080966172667117626) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803241) (lf 7674512144379207122956) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244369) (lf 120960238452816) (lf 3244369) (lf 3244369))) (node (node (lf 6912598055) (lf 17046945918) (lf 6912598055) (lf 6912598055)) (node (lf 52232238784527) (lf 1144050653250650188) (lf 52232238784527) (lf 52232238784527)) (node (lf 62129454063665) (lf 7674692289463813898254) (lf 62129454063665) (lf 62129454063665)) (lf 3539327))) (node (node (node (lf 7379454317793767374980) (lf 927840488210939956) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 483379) (lf 1135043453861691436) (lf 483379) (lf 483379)) (node (lf 136904298930377) (lf 9372081023002843512934) (lf 136904298930377) (lf 136904298930377)) (node (lf 136904835801273) (lf 87971265249306) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161240211) (lf 15033171975) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860085) (lf 927840484519936052) (lf 68723570860085) (lf 68723570860085)) (node (lf 134706081112293) (lf 1022418281489170468) (lf 134706081112293) (lf 134706081112293)) (node (lf 3506477) (lf 103365904662576) (lf 3506477) (lf 3506477))) (node (node (lf 6241624085) (lf 927837191353778222) (lf 6241624085) (lf 6241624085)) (node (lf 8486466154191170060422) (lf 139650460008506) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 6493974566855176880140) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424613)) (node (node (lf 3825606697) (lf 1117019162029260902) (lf 3825606697) (lf 3825606697)) (node (lf 1071970524325265550) (lf 9298167932724164952142) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1085498367919390896) (lf 82473304375316) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 113260301967438))))))
set_option maxRecDepth 524288 in
private def p27932 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x387c6c6833102de3a72862c6352187168434bc68d0d2d42d627690b48e3b1cbc3dd871d05854306273877b0df213e411990bf8a5e42f612b85fa8dfb1e9437e50bb9db238e41498f0e99a7058c66950b9806e00e431f8fa6a16f173420b83fc8d331a3434c4f8984423e2285ac5490cc24252859c257048142c66c581631cfd42be2e684170bfd42b62a48ff18b9217ea3e9c6971fe21f4a3adc7a50eb539de8558d8102c639da855c15b02de35ca81ad0350e5542a6226862aa12700dc01c9092a14f0a2c31550a58d22088417150a38fbe409a850c21f05f63fda3c0c2970e2f1e043d287169da7077c769509f8a3241ec171509d8b1a17fa84dcfef0e611c0e3ea87029a1b071c68041f183e2343284cc5cd082e17e284bc7d50e560b8a1f0c21d0b4a071c1f050958b9214a2767c4a91f2d374633184770d011ade2e7826f0bf50f8632985c30d1e077c6e88ecf07c21ada3c5c4eb21291d663c587bb0eb1425631e85530a11424e16a82b8a1231e943c040ab807a02aa847c6f3034141b62de85168d971ecc365805e881f103c836805ea11b1dfc3dd87caa11704ec03f476783421d9c23947c18eca1b863e086e0a113120403f5077828a41da3d5c7c90f56185236dc7c30db5421e51482ff147542160758110a10704f408c5081883e01fa83fc7bb0e3941f631c87ad8f761eb430a46d38f821b4a3b3c7670f661bc283dd0590e6141e60a3907781c201fa83ac30305fe2092839c3a90d0141c6071807e8e373e3438d46cd80be1b343b4506da0da1b2a837c76720db1ecc3af506b81b201fa834c14900fd419e13a827300fd41963108492a0c71a443bb47638f761d8a823c5b9080a15fc82383e4a0c30524109905f81ca01fa82ec7390e69416e38f90598f4a1e327fbc6911fed1f4e3e9872b0d631a3c358860f05c5415e7db87c4a0ab40442ca474f8e9e1dd63e48774a0a70dac6964ff989d23fe2828c6530b7a1aba827c58f0c4a1262826c36b0a2d412e2d786a4a03312842d5809f1f613dde1d3807e844b089417b8f77050e4062824c6f31eeb1b3402f42258b26088c1128f748e4b1ecc39250478f2a1f243ab47298ee21ca2822c5210acd1b1636286f8a08716dc35750418b9e17fa3cbc7970afd40fe2e586b8a07b129c81e85850d5140f625386a72077186c24950398cce1ae280ac629050e0a2480a849a8d7b1af43e35037880a179a81ac6c50f8a1a5a819c0b107f53eb60ab83bd1f5a08940ab82f6a06301dc03d81b0a04717342fc46b58b861ad23bbc6570d651b0636087769fd7017c7f582ce824303dc0904ef58cae1aba243cef5057e39ca241c5a920461aba231c48300f6121a22ec4630c421172817c5c5205b1a3c32b86b087730ee41da802aa0571a3c34a90298e0a409e34786530b7a1ac228dc4e90a35409627685d306f219a429650238e0a1a6a810c20b040a142a80fc4ed09e2079a3c9c6c50f2615fa80ec69d0afe1f143ea8792a0371d543bc86fea0330a2480bc3bd202b0eec01550139ffa1f62808c4ef09e200aa807c65509621aba3a9c7a50ea540362cf840520170ec404f83d2a0131f1c3e4879ea00f3de43ce50058b3e3fec2f187030faa1e72801c5b720031a3c358472d89d619042d8850a8e1709742f347059fe21f4a35bc4e90afe1e5435e87050f121f5c121851b07c61ada35fc4e90e5a1cc435e86bf0e0a1e243cb82430a360f842bf46c38d861c2a7ffc7071ffb1eec3c54ffb843a09741204ff986d6146a7f6cfed04813fde13f82e2847b15cc2be85e7047a0f9a7fac22104fe0ba27f9c43109251abe34786ae9fe31f543e24fef8f4a1c227f6c7090f4a1f6a7f5c7270d9b1e6c3664fe986920df215ec039040a06dc0ea42b38566187415e40f588621252079c0f501e618aa7f3c0370c7e04327f2c6230c52116a7f1c037028201fa7edc52107423f6a75ac1b703a50d7e27584ef06bd3ace7598389070e3ad2759ceb9071e3aca127c24f05ea06f41134fdb80923f6a7f0c049041201fa082c0f102093f7e078814102093f7603b807500c63f6e0f4802906fd3f6602583a100fd3f5e76585df1d813f5607f8035020d3f4e1768158814300d405046f78f861bda7e8c205009206dc0f4424984923f3e024820703d51d063e087409f9b16c432086a49f970b6c16e807e9f930eac03f4fc79f8e1a743e286c50e561ea4171857b0c293f1e2b785730c2a0b8c3d687bb0e5d3f16077810a8ea31bec3a88fc39f1615f41ea4fc180e612127dfc5d907fd3ef60a7815100553eee2188f8309363ee61dd837c9f6f1f543954fb58b8a08847d9c68f04fe195c1748f8f0d61109e7cc84ca8843108403b84269f63100c1d883d29f5f198c3424fad8c52126a7d5c593044608947b9cf7309353ea620184ce9f1716ac7c54f8789ce18e42d28f869f4f0a0415d4fa5849a06727d1c4eb0a113e8637287b30da93e7e30d84989f3b0b5415b4f9b874a1a027cccf790ee53e5e2188f95876e124a7c9c3b709353e4631b85a906121a5a7c7c7d71f1b1f243964f8b813e08e27c4c27d05c53e1e0e384fc9f0b100c2654f83876e3e06218849a9eff18bc2d386969efb09fc1734f7b86920e6c31e83609ef31f543e94f77893218a417b4f7589323dce21b843900553dc61a783828ac712ac1d8836b07c915862b0807d0ac5) (q (ReplayFast.packedGroup 6 0x1f560228ed28f93019442c47c384ba4012284c4eb0a111eee32c904c8f73012c7dd45638b7e158a3d9c4e91b791ec631087ec8f5f05cc42147a982e242aa3d2c6911f111e8e01f90848f3713a48364799842641da3cbc5bb1ff51dde34787768f0f02247e944f789ce13da28bc4e90a2d072601881c886b300cc1ac435b80660d6a088c03f0221040e0178102815300f4054477d8d223df21b7c04306dd0db6021836c8d671a3c359451989d214623bcc7c90ef91b3e3ea86ce8ec31f543c3473f8f361cfa387c79b0e1d1b5e3cd86d68e8f1e6c3b047458f361d1a39ec7b30e791b963d986e48e731ecc3a247218e721c8238cc7390e311c0639c87008eab1de43aa46ed8ef21bb23bfc7a50f2d1dc63d287a28ed71eec3dc47158f761c5239bc7bb0efd0ece39b83b28e971cdc3b547498e6e1d22388c7710e2100363e1800c8e771f0c39d46158f621852368c7af0c291b3e3d486148aff1e642bf43b38e960eca02fc6d100bd1b26367805e8d8f1b2402f46bb8d8e017a006c6bb00191ad634786b485c71a4417142e98d220ba2172c69105c90b9e34882e68d2b1a3434a469d8d1a1a7234dc68d0d353dfe3468f7e89f3139c27c44fb89ce13ea27ec4e709f93ee60258fb887d3012c1f45083808e420a83ac4ed212940d606e80a0a04313ac8104fe980963fa2090c0470241403e2e1900e9d6b081475a424f812a093a7efc0371fbd3f6e1058fda820b00dc082502981be028280fc0890141079602481e483cf01240f341e9809207a20f6c04903d90dfe025837e8707012c1c1437d80960df21bdc04b06f50e0602583809ee3012c7b841eb809207aa0e9c03903a5028e01a80a2838713c40e1435389de0d4a085c0370215041e01b8106816f011405b40bb808a02ea296c4ed0a593f1601b8fc48237011c08d411d808e047208fc047023d02e602280b88167011405940b5808a02d2052c0350149042601b81088233011c08c410d806e0432285c4eb0a15143e275850e8a5713b4295452989da14a2293c4ed0a4d074601c81d083b300e40ec41d5807207520ebc03903ad0d7601d835c86c700ec1b1436180760d821b2c03b06c93e463468f908a1b13ac286451189d614421f5c04507d51fa601c87e88f1716b43c54f7b8092407a1afc03b06bd08be01d8f7a845708bc1158d929f370be41a04ed381660244766c0930b293a767868f070cda3bea080c37f09de0d4431540998c56040404c4e47886610d40154e1f9d623ca42648f2e813316442c78099202136f62de851887d703641f58dbc87d30fa47dc4dbd812602d26dac045009209526c6c63d0aa61a02628c5a5038e08ca345c68b1893012c22e494989ce13a463443e78762100c1f348e38ca6195462848d78326138a466c8cd095e12b45fa48cd97fe12c462445098c7a3e6c28448c39d0622ce0ae8d98913b38c40ad8e869123198c22f861b0d09216608a847d10b121fe2e285bd15c11a2e331845d0d16117a42cc66308ba117c1ce868b86a20df2344c6890c2e1a2a429c47f2111210e0ad816f1aed204e09e813b0d09203e24084e28fef1fdc0b981771ac91fde723816f1b691fa6033801b03a91f1e23f84e28f2b39046de83dd1c7d1e362e6841b0bfd01c62e6855d082a17e2009c039006e246c009831900e20be440983c185aa0aca038c0130d6e152418c8321123600ec3c583c10c7e424c13c80710f1a22c449d8949043e3fdc39ac7350e72428a3c6c5a90d1a134410f82e30c6a1dd6346903489a30c64268472b8316126a268c31f0fed01c601d878b10862104429863500e10f0600986b70a920c64190891b00761e2c1e085a909a222c4446893b1292087c31b872a89a30c6431a85a90d6e15242e783210d1a0c7c3fb821f09a22274448872b8b7a1f4a268c21f038e09f484b90c08783004c35b85490642246c412884310a618dc038d02900761e2c86188408027246c01d878b006e0184009803900de1fa4038863f05aa424c15982790c46079417c8683216a14bc34684d10782087c17187310f4a1e34432872b12761c2627487088e57139c48487098b82196c6c643c18b521a34458885d1166139c31a821d03be170432d85190f0e1e243ea87c90ef61f143ca83c109ed1346421881f105613a42e0865b03be088484f43c18d3a15fc1e088a287c313443ba87c680e3246c3f488130d1a00ec3c58061002601bc0f290b500e2216444688751122139c2d0822104fe0b8c0ef865b0b821cc435f87a507c221fa038c06100de004c48d87e91026079485a868d00761e2c40785a900e221a4458893b043a3e2427481df0cb6170439886bf0f4a238c1f0c7090f1a173412090bf0a3101c6432891b0fd2204c40781c709ce004c00785a90c6e018403781e5216a1a340358015007201c410e8e1f1f121cac3ea877b0df21f1486084fd04721a742e585cd079602dc1be88cd11860f8446b4e1f838e42d401c8ed31165203e3f4880e9b1b077c28c4813a0ea21d4184882a8fa71a343e946c58d8a1caa407c6370d1a00ec3c5881f105621047c485a120691fb630d844f0d091fa63f4863f0502424a3f4c31b0fda1fa418487f28fdb00ec3c5831b101e01bc009806103ca42d418d87e90fe6071c3f6471389ce1dec38984f9052e14bc16386828fdb0c6c01b803500721fb440981df1d9a) (ReplayFast.packedGroup 6 0x8442945249827e0422877c52d21de149a923c51104223e8a922c409080e2aa2921ce811b1e058c71052418286041291fca0f158a071c545523d81aa43a291dc5f50bde165280ac629202948e6300833f0d1148de7e5807f0abe1a2291ac4770cc648d420f841d1f961a14344861b0a920fa422d52358b16161427185ff0bf206b42ae9066a46743e43574603a0ce180630185810c011eee27487baa46318ec825522f8272046a872c69521ca19ba916c02503c948ae09d811ea4531d843e252278f9a1dc42f0522588423d8280ac49b077a4052911c43108b548861bc866908b5487e29d866ea43b41743ef9000a437054c7c95219876e0fd290bd1f909f11ed633787b50a2d4856800857905c5484e2a185c90bf148460d2847909c5483e2e59038a1c306a4870520d8eaa1e0a905c21103b1482686b8684a40f0c5435352058b6e167420485e0a407087c17151ef8b6e192c29d91eea40316dc8f7d1ef200147fe31182b4a3f747ec2528aaaa3fb0a047d382b50282041a8fdc59b0d360c3450751f98ef21eda8fbcf7920011e9e38087a6a3eb128c182869aa3e718dc17f8696a3e310c431551efa00e1782390c70903be1e3c39082c48027157c009807ea3db038c26c81b0a32319e433a862a8227009400f8113232147ae08e91e981f603e431546d98e921b628f3c159063202ca8f2c0eb0205478e143822305ed478609f8106a3bf04ec10482dea3bb00b406586baa3b714041b051d98be217ac2ca51d78cfe0eb42b38511238719fc8e191d58b5a159a8e9c4d30bfd4746322851087fb1d2437543f787ee0ff28e7c4c91ecd4736072842aa39701cc24551c987420e028e3ca5d08d2294a8e2c14709153dbe2ef8f6ea38719fc2b451c181ee420a8dfd189020e123431f80f2a37b0fbc05b51bb803a01fa8dcc36506ba1214244801d0ab6214a368d0590da146de07e862aa36b06ec0ea51b3840a07928d8c453023946be0788106a35b19fc16f40b5810e034c05a46b19ef23edc35851ab8d2246a43bf87310fb61ac28d4c60d0c26469e80091a59f1e0b8a8d1c20f03a54686092919701da1b5437281109eef00ec7bb519f8a0e0d928cec43108bd466e2b69000a333030c0608ea4a32f020c0555195819e03146e451939a52342c28a8d3ca323391c22f518f8c4618a422f4dbd873636f28c6c30d231716a434d5189828604328c3c6fd1f1546160a3848500ee06c28c1c7050d35460606d80a4a2ff04e408f517d8db61b8a8bdc1c51f1545e606980a4a2ef171435742998e2a0a628bac64306260a0435291738b0e0bda5e1c403178545c60fe8f74a2df18bc34c46b38c961aca8b6cc1508d230e28b5c5a70d3545a607b811a96db2db42018b5ea2cf07141aa8510a2a3192c8a8516580e6041a8b1c5d30cd20de42935161875a15aa8afc1c70c7213e28aec60f0d5d456e17f87a4a2b3190c18a86a4a2af15cc34e513b8b4e44ea538c5a10b5229c28aac2c70585454e177862aa2a31a548a7c7050d65121e2438f16a29b11dc8a1514b8cd218aa881c5d3220545263228fa2a26b18dc2d49134a28f16a434a51458cc244fa8a1c663227d43b631b90eca283197c89f512584fe449289fc63f05aa1a1289ec137023144ee2d48a46a273404c38451378cb6077c384905ba0b60b0289ac3090d393df62e38f7ca26714bc294513184fe0c14172512f861618dc34c512d8c5e30e2895c6cf0f8944a603e80790919449e31790c6a24b09ec57c4f9d8c7e3e72891c27f05c9448609e811ea23f447c5a682fd1729447e185830515f1447610481eaa23701d403c81b0a0ab055c0aa82f520a91efe36087bea23301cc215511785020ada88ac1390231444e10f911184fa0b9a887c21f0ef94436140862aa2171f5c35e8694a213168431a8694a20f051403f51058dda060a881c37907e94406315834d869a0d7287fc6650ba21ae287ec2d50d0543d6293852b0b02175481090f503c943ee29784670cdd43e63828696a1ef06ec0e850f5836e142a879c34906f5425624f90c7080642543e750f1841615aa2a7c47f0a9e1a02877c20b03c943b6185869ca1d716c432086a28f6b1d843da45098ab21422867c5b1219d43a604780b2a1cf18ec84483ad0d09439635e87b6a03b0ec480e50e382760462870c41909c5437e0d78fcaa1bb085c2b250db8c6214cc33850d98e221b2286bc141021143560e387128177023c05d50d39d963b0c3368eaaa1a31b2438882649da73b4c7b750cf8c823e8a823c66300f211f434490470d09433625386a2a197023c05a47638b0a1a8a225c65f0d7109b632c87db08961f62134c26d04d201fa225d0590ec61e6c225852f2193119c34450c7893e430e2d386948ac7100c2b150ab844242aa860c3111f9942fe1db84a7092542ae182869d20ae1df2851c5d72071427e2348f66a12f038c0d850958d82132a80ec68d04420c1480e5093841a0762844c63b0d05421610a8564a0ef009c08c506d81ee0462826c6c90e22099a21ac45d08b610d408c50478c7a1592802c5a10d393fee234866e9fa708841744fc7841a07427ddc2150ad13e2632f88588173035c05c4f7d843a1dfa1fbc58b07ed3b4e78b866d1ecd36f61a4837e90b3175c35c47138c721c4a35fc5c70d7d210e1d89046847b171c11e44838d1a120a3f6c68d1f8d))) (q (q (ReplayFast.packedGroup 6 0x3dd43b48472a53f4a241fb51b786ba4a241a583f481ff03fc8db5285868a4a1294ec3db25094a6e25c84b2a53300cc1c78f74a52f0e7c03f50998106426294ac14709194a4e1fe836e88b3116423751ad829246b2948c52103d14a3e1d0837ea51b052433f83ad09114a2e06d80a0a5130d241cd835ca50f0e94242528587120db2941c21700fd45a60c491688103020405f80aaa503154c2d685faa4ff0e7c1bd527d81ee047293dc44906d949e6077819b023549de1088fd8a4eb3e848cb527387521364245527181e2492a937c011003201fa936c1bb051549ae007801700fd3f9e7f38106855b03cc083429f855a0a7c315526987120f6c206526780e601dc24652658752038c2114fe79fce03ca931c6630cc20dfa157c2170acd0a8608482a1055e18aa930c41910a5497e2e98528a49b0aa47ef408b811602342ca4205840a493284cc3dd015508fe11f80a88e870664874473b870e0d141b683590e761d0a1f9c5ad21310fc61f883f30b2949762228110a4b70234050525980e601ec211525780f201ec2908568a4a30e842908fb8a2e300c4094803f073245c2927c023016d492e0a181069f8301dc7e051ef842e083c28546df819a1b7a123c091048e02da7e4c0e51f9135461d1835c9a87020c05447a98f5235440af8d588ef313e43bc87889a7b34f425f8d42a363023c80851a181824682659ccaf19fe346c14a8cb29a0703046524bd58a72309a5a0c53117a92cfe27584ed167b2cf45a08539167d07c68d881f11a0532d60a1848c969704dc0778106968f2d2c5a34cafa3de32d41478caea3df0a441498d00a3bf036404380a0a36307f40fb8cfa9fbb3f740b8815f19553f7665a815b19b5325606380cf192932467ee8c9102de32d27eec1711fb9436600b8063014141ce1558504a08b18643524fe1810e02da7eec17519093f6e1cf848c9bef1b9c0884df18bee43726f5c77f0e620b9a6edc59923dd375609f810c9ba730ac2988c329b8f04443e0846e9b8b03c40854b4b8a622d2a6dfc0bf1ee9318636980a88a0b13ac278850498bb317462d853b18c13176299853918b934ee00f80a099d713d46754d2b824a0442609c4eb09da304c2998c10999f187c312845e8cdb351c69f866d1a3d250e05783fa923b13b427881e8922b13ac278821103a9241669f8d37099233e247fc3a306c123de15f8cbc911f050408648858fae3e3417247e389d613b403480670ac91cfe06f842a8dbf1b2c93046dda1b2098a366c0df08451aae30f8619075641ca33dc4b1138914960a8814f2021141610781d488af18e427a829686e334ac69d8445199d0d6e27584ed00f601e42b242bd875617dc158c0e5085108be32086aa80a316dc3259000800b00fc0028dc4809f1b34237404d827a46c2003c39f0911001602680431bda115c2298df106e200146f5822f0ece191428285251bed00161588dbf06e2010c6f6845708a637c46fa843b009a01046ea87e3000a2214003835b09e60af46e984f5052637dc6ed867b23bd001e02384bf097a373c6f7813901c601fc7f082051bb60a4c6e940058876001c002804f00a20a343218103123a1b7436f873f0e960d64237849f096a12a46f942b186e2010c6f6845708a637c402680411baa3f1415882af0c7e19146e98ddb0ece37ac4478df704164112447c66d09ea250a3b3c34906c10dc60218ded08ae114c6f88df5087601046ea837107420e741cd8fd11bee37bc6f58dd3097a13d41adc007009e0144237835b08b31cfc3b44457809a01046ea80431bda3f6c6fb84571be21d9c03d807d023e047401280f701de07a46e38dbf08b2245447b846911fe06ac0ad8dce8ecf115c6f880431bda01046ea8fdb1bee1d9c08e813b1bb61a2492e4767809a010c6f68027004a0dfc22c85250c8a0d846f58915120a19b427a8ddb055a374a292c0411baa477c92f4459808637b40208dd50a46185c31f822f0c7a492c6f592571ba5115e0218ded008237547ed8df7009a04f41cf811d091203bc31f822f0cfa18f46df8deb1bb60af46e9829309ea223a026c0411baa010c6f68ca9009a04f4229839f023a009c8f4852506fd01360208dd5009a082410586891bb637c492e8df6809b32a40218ded008237540268dcf02721d9c6ed8457023a00948f4852503d1115e0208dd50272010c6f68ca908b2115c8f481bf023207a40c492511b8e477c19d82a11bc605946df4767809a373c09c80411baa010c6f68ca90ece3f7422c91e9034e04627eec11d1fba14948f447e5876e0fea3b3c04d1b9e04e40208dd5008637b4654876703d200940df845702391d9e6f880411baa010c6f680471952148429292511bee47a4336811d0fca0dc403f445788ae1164315404d808237540218ded1952496422b84590c5647a40df804d03d207b403c831f023101360218ded1952116422b862b087637c492780411baa14849288df7009a19b46ed91df053a0a846f181711b7d0136026804f00a21d9a92ccdf1008237540218ded24b21484292925124b637da930c6f10341496e65480411baa496c92fcddb24bb19b448a525b8276477c08e828501f618aa92cc0411baa010c6f68dbd1bd63f447ed8dd30a1e37dc92bc4f51209495610481e8a4a703bc09b811ca4a314842928680a49f12fc6fa524d836e0742925c1d5057a) (ReplayFast.packedGroup 6 0x4ede3eb8f8d21414ed62a185faa767171c1d88792a76316b47d1519ba3361a5298bd315262e124a87dd16321f648829afc4e926bd316e29d8c5aa75f16643bf53ad8c3213ac75a82b4a7573fcc2c590388a17190428553a98b163e029d3d2ed267a17fa9d2c15301e94e8e2d786a2874f4ca41d353a1854618aa9cfcf790df14e762e183b12355046e09b811aa737171487c539983be146a2bdc68f0af54e363488f8d27194e5e2e2900093c33de4028467b8cf627828fbc5b70b3643e28d4d1f70f89185639791a88af715ec30a87ad20ba46a63ec92148af715ec8d45395874a12329c9c45f08ba10cc1be539182ae0554808538f9d8e39240b78db6a71b4dec3d5538b87460d929c4c5a7179135b60bd8d6ca1df4cd4877456ba5e20eb42b55387874a0d929c2c6410b621442994c03b007214421d3d329074d4d6610e93590f991c6638c87d0a707022c051538188020f4a9bfc58f0c55405e1419016a6fb4b34315537b8af6184c171537988ee198c8ce537780f610929bac52f06aa3e8a3b4c3910ed129ce539853114f14dce3308526a03b169c2e3901ca6e30124025852ca6df077c3cb45198b6a14e43268518a6db15dc1e9536b8a721934338536981e6042a9b3c3b7092d429e0138029214d4b1620292c4a6cb0edc81953638c9a145a9b0c4e90b7e1dfa9afc5bf0f254d760a682e68bb317641fa535b8f4e179a2b5c0790ad54d6637e8236a6af166429d85e0a6ab10142f04fff84823ffc28c51339fde1dc412085e303b644ca9a9c5d10cca14a21d3d1d1074e142a9a8c023004e05621d3c3a706b92f4e2ce859917a54d3e3349074a69b027c2d58236a6970ec41ea4e359c6a368c0b78eaca69316ac3bf534782f605f47565345828246ba81bc5b9206d40567d5901505ed4d0e24a84970c52164c17b4c6d98da14cc63b4c7b8a7631ea9a0c62109354cfe04580a0a67b03740524361874a0d8299dc5bb0bc54ce63308528a653073c0155325a64a4ca41ae434b86960d72742c08b206938be944850e9b3f38bc74281631b3d4cde0a18108a66b012c1bb802a9ea70dac7a953338a6231fa998c7610f394cbe29c8c6aa65b4a247d183a1248d4cae7f2908308c9491e92385691f454ca6992807d074e074428553278b3e08da992c511248e0742819c5d920654c8e6d38e8d2643022405151a385024c840788fa723460ada990c28123fa074c03c820f020e0ada38fc1df058209047f7871ea3ff185c8ff531f815e0fda08dc0ef02354c765dc809f14b94c6e12b8600a633168431a84f8a02f18a41429017093510e624a849708724c5e1de802aa62b10dc1dd8492a62717341fd4deb8d2237aa988c5af14b54c3e2d184e7038e087418387930df23e2a82dc1df20b64c362998708a6170e841bd53098c7214ec98153058b76171461e51f98b4a18e429d930323f2457a6c7c09f060e363a3bcc5990a621de498253078e021f4287cd0f92001420620e9080a2b747cc82b915aa60b14c43844bd58a762f52981c2cb0ca219c2974c21525d1004e2ae8012a3730e948dc510b8b36442a97bc59b25ed46ee01d91ba88b30e4422c42a182820a82080c04b0201210e2ce8842a43b195c90e530180e646ba967c39d259d48ce3259232847f020c11f411380da044a89ec0ef2279475e10b91d68e43196c39051a98aea46a2823c07b208d1f0e2dd87c2a40709fc901502d8b6e40b2838c04720e142660629098a4bb04a492e52ff89464aaa956c3bb255947b609f91eca5fb04a48f251c3875a470a2a7c6610a9d436e32690daa5f70e9424452ef827a4bba8edc3ab23b54b461d092d0a4e7051c9395279826e49e28d6c21723594a461059290a5f30e941ae526589b249923ddc5bf0f75484e2d69212a33308340e95195818a466289dc0d123293fd62cd913a94e3166c53847b38ca61eca3d1c1230f451e6e329879a98c31a447fa470d81860994630870c8ecf04fc8d74005807a00121cdc39b0ecd3f860698fe086bf0e941af50f3873643ca1f4c39d07d13fa61cd8fe89d6b00e475a521da43a3fda885d10b20594b3614292cca5ef43e481652f58cbe40fa979ca550b562ec22b9c56d0ae6469a978c3ad091941a61099068a5df115408e52ed81be0292975c3a909114ba68338568a5cf176487452e58cd214aa8a4c1d12292074a766c63d0a15091e06b80b7048e3b32971c58507f5467e1d3919ea377107c8dd835ca5c304d436552df9a76041a96ec0dd203d4b6e06b90e8a59f0af41bc92cea5b3037c80f52d78e1e1bca96ac66308c93f2606c80b6812f08547e44095812e02542ca52d381ca08542fb8276a5a314741f6837ca59f17dc7dd52cd850600aa8d9c1b723654b2e1a48d50a593036421152c79ee605540155071827241c238dc27f058a1c6c171445988b20d62962c3b107994b0e30d86210d091ec622e86630f62116a960c4ef09da189430f845b257f0e741be51cb80ee472a95ec4e90b6a1e4a117c5b1045d4abe95292af13a54aee3ef8ef4a5730a041878f9ca56f152434452b58872124a959c7cd212213f2958c0d521954abe25192a513b94ab60118027086e056424c52a981b6407a952d2a503564aac95452338c5e48ca955c4a517614aa60d58c22a54f233463352a58942128c5dd52a38c42186c34052a1871e0d141ed927a8ed3)) (q (ReplayFast.packedGroup 6 0x17829bac5b50bc14d5e2d891589fcb199c31584651fca04f48f48118a69f0d5429790cea693505c300532384fe429281bc59d206d4c462dc840726ad4c263349430983311a460c523f815e039a90fc4a926cd459e204859d0bcd458e2db85e0949716745254fa98b864d224f1d16313c5376e2578fa89b8f04a46e3457b808200fc16242c38bc24dd41e84297852e0b0c02887d71f1a15ec317830525ed15ee9f68a5e8aef139c2d18be4852f15dc14b921f0586376c5dd429789d60b0c2bd85ad22ce0a5c10f8301013e48746d385b3270515de2bb921e8af715ec61d521f8586459e52f857b860a48fa2bbcddb058630b431885a51776376c16182970ca209fc10f8301013e15ec9ce9323085a15dc5f74ddb860648fa5f2c6910b8a08843bf4a8b8c6209fc16581c721420beca02872e8c2b459c7c54577829a3e4a2b6c631243d142e25786b485870a5c7e6934f058615b42bb86150a16456230ac577052e3f345f289d88aef0c0410f921d0b6e27622b6c2c312d20a5c9dd849d209618b42d791590d5a194413f82e1043e0c0430a8573243a1dac19585770b6650ac9e68a8a85870a5c7e6934f0586376c8ac856d0a174c4452a8a3f0a16295a2b6c6510ad94c0e18f8ac89bb70a5c1618fcd0ca215b452d8be580a21f643b59308943f469c564456d84fe087c18091a7243a0c7c2db8ac885d3053499142c3852e412c30d82c305d206347c942e9852e412c31685af22b24eec7e6865117ca4e041749001272e170c18f8ab685d30b2c328827f1bb50b0e14b93bb093a412c316861b0c32185c2d79159269e194413f8a1f076e17347c98595029a086c7d982e90ada15dc2e2872f20ba41fc3b587df20c64f6c2568a8b05964c0c16186730a5e043c233942b08be2b02545ca2116020c0454553db893a16bca198bb114aa0bf45454a1f852e412c31685af22b24eec7e6865104fe2f949c082cb143e418c6edc7d90fae41fc3b58f8d058219cc98190a103b614bc6ed4a1f8b5e45649c08297095e287c17e84bf1d614e06a16830114412f969a7943317ca29542e193e6943f0a5c825862d0ca209fc9ed867327020b2c50f91a6a7b71dac30a82fd143f0c0450f53818ca219cc33782cb0a5e50ac544534f852e40f2984ca57261228828e1c047022a4202881c217238530d631885a309f1289618082fd144910f623484ca852f10f417c923f052e297a21ec297087a0be491f821f243a16f42e1920320ba1f7c8318bef095a16cc25a866b186a30644ee837927b510f614b82f9247e308c21e8c3b0b6e487410f8a5e887b0a5c17c865104fe469c91f8acd0c2a1dac1378a5f043e480c90e905d0b7a170c3ef8c3517de418c2ba8417215e30b430085850c6214bc881857b0cde10f460c523f8ca218bca0550db8b5e42ba6edc66b14ae471c86d934f14b12a2e90187310ea6507c04f825707a610042ff429785f2194413f91a7062a0a5c3188633164a2884545821f243a16dc2de8b2927c22c9a285c4091bb50a5e17c865104fe15ec2169381062a0be413f86510c2a1dac38a91a705964c0c14b852f038a142c396923f14ae4c2452d523fa7e6071c614450b838a16bca15850b247d4e0618a82f904fe15cc8d3942d14422a2c1db821f2406487424987310aee16dc24e86a10ea62ca45809041013e4e02a16cb13285a2882a19c4a716453e162578f84a8630de4232542f89523e52a16c21f0b864872a15c5af0d6d509610f94248ec7125424b861b0ec550a60398424a83f087ca0f93ec957b171455e540b84fe50262b986972812502aa13ce391c3a057c0ba8e0f203e35a2a12c5b7243944162c2858b0bf51cce8828732a8470bf4549542180ea01cc16f53ff80f24ffaa0fc6c52699507694684e2a837137c97584e0846f1b1411b541982d2362a55ec5c315794fbe10f93ee8da313a43688708a82f4844271847520cd50560ce831f1fc1504e4bf9163130d5046334845ea7e310c4334914b27e2116aa07c307281b087412e934ca7534ea481c43a78b5a19141d3532784420c0404f825d05c61b14993540b8ae643e2a04c7c50af2501e7db8ff68f8714e40ef87c2a76b08848d4514b89da452a81dd03b0d454d061db934110b146a617187aba0ae1a722bac5c9276915be3d5856f0aea46a434a52f78b6e4bdaa02c715052d500e2cd8694a803084c7f153ff80e609da895c4e7225644229fec37306a50a6614c90eca7f705140d8429985321f2a9fcc48d08c14fde21893f58952124a87acfa3251243d29f9d3b700a14fc6141901706ee3ef28a5c43122954fbe180921ca7db0c0490153eb843e48729f4c1df0e5e41fc16053e7843e0bec90e53e58a5e1ada9f1c02502b14f2621893c91f054f862d685430d6d4f7e86193dd8e0a403a9edc6690862119422d8527022a4bc28abcf8d0d7a455c17153d9a0f61c229ebc14d01e94f5625480f4a7a70c1490e53b58b5a4ed29e8c3ab0845442e2db910aa09b030c82653cf84424eca9e6c52f26054f2e348821f26930ec49a453c98cd20de491091c108c94f1e10581eaa337077c28c47ab8d1a1eac3d687d70f96466a9e2c5390a2d4f0e3259042a78313b42b08d46a77f071c8af87178e2e0a6a98dc401263538860e383071c4141061379040a34f171411091a6a77b02540ac53bb8b5e1aa29dccfb70ef5) (ReplayFast.packedGroup 6 0x14b4294834f261511b699181df21360902217c21103a5102e08191fc877f16fc7fc439b87760d4a174c4a50b4e43b20dac5d12071040e0818617207e040c19081b5064626020dac6170206216419181b51381072682b90c4836b040c1919465073616840da82e913b2268c4da84e703921e74984439b82060c8ca3543578c9e0dac2df87b484c70bd47d541b5863a040ea058bbd2816190c621862d020641d43db41038206502c1cd82e90c5a19443378467036a2b3c18f89de836b502ca3286431886168431689df03560c6c26f8b7f093a09fc110946c8207502c3218c4307360ba43168c25218e1f2c3b5810308062fc40c28ecf183506163278ffa82075194316940b0c86310c61290c70f9a1d4c24f85a10c36040c1e983af27e9040ea05864318860e6c612849f020606142548f091eda17dc7af418585d20e6ca32862d2816190c6218c25218e1f348488c35045a2982081d40b0c86310c61e94650b420e6c87d849d22121f343a987710206102c2f480c926d9040ea3282e92816190c6218c3d21f6127488487cd21221f2c3b5839b0c5a16843b8930917e206d42da8c371dbe306c32786710a7a11b498284f706ae30d43a9892512421b2438881030bd24db4116826282075194a058643188616841cd862d05d230f487d849d22121f3484884f706ae24943e5876b0ee24c245f881b50b6a30dc76f8c1b0c9e19c429e892108da1b1c36d9305159e0f1ca3282e92816190c621849d22121f2c3b5839b0c5a193c23687cf0dda1a34146861b06322dfc13f912b085e3e4c081814d060a06120dad40b28ca0ba43218c430b421dc49848bf1073618b484884f706ae30d482c868d124a2484273828d0bc6178406881f9077e1dfc0da86f50dee1d04363846d18364a1476f9363186d11b6327846d0cdd4c262dc9354a1f7502c3218c4305d230f4a3285a10c5a521c5f885b926aa1e7c83ac6bd1efb12948614edf85d2194487d464587420df2114c4e728f5072634893ce836b07e411481b5039106e60dc822687370ba4a32853b281630f4a3282e90a66502c61b839b26125194a4a85a10a5e502c316861b0c8a2fc47ca8417093a1804530809f061a095c137869d26b22b3a322d3090762502ca3294950b421a3429784e70c5a2984252809f061a1a743e687531efa0f4ca408ace87375254984940b184a127c32286170b9214bc293839b20ea519432184a91e9613d475a8edea92717e4a4985faa92f3b0c0ba8db2a92b502c3218c42a927039421152b183164ac2984d40b177a1744a1843798ba60de4984819507fd524614b8b76a91f40bc4c147b58a661ed2a41cf79205e2602a05d48f28160ba4a48948328ca186c81785a109ce1f6c3eb86bd2212127424a849302a60ebc5f284a516ad5246a47940b28ca26044da902f0fae1af42529108a91f0ba4321829716fa0c6c4ee540ba8160c64a46c31f1345522e14b8b72a6ab14ec9aa54898b9a0fd2a43c61b1f2914f629e81fb263152160bc8ec8a9070a5c18d8a9aa8ff0a5c5b34b6f852e2dbaa3ec297172951ee2d28f7ca8eb0dcc1fa4a998b86171454c5313876e4c4aa35c64313b9504ea098982a8170a5c1744ef58e0a3bd2174c2e928d518fe181940a85d35194a3a85a10c7e18b417482f9061e2dec52e947f280f087c34e94070f890ba631f8a5d17725194a3a85a10c5a51fca3e931d0d3a1f34174863f28ea1a34a3284e70c3651ec10f8fa91f262fb2a40c40104de1802a3fc4a5177151f61868a5ca8f72dec18d89daa8f3159c30054778c36185c232515d8d1e170c1d8877f0e621f6c8ae82e2a8eb18fc3218c3e8f570c143d554738a6227faa38c5b71de951aea35863f13b54076252901ca8df0394212546d860a46a2a35c63f06463102a32c63f28ca191461554698cae502aa32c64528ca30bc14b8b7528cf0c6c4ea54658c8a48a619189d4a1f718b430d90fa8be717cc2ca440f871e103a34ac37308c914662cd851924521a5255fc5b90b762afa7d9c21f1f65374e6148c390a6630c25eacbd51ba531c629c853118e1518631e9460a8c7154c30054618b96197c28450cd8c764332a2fd3c30812109aa2ec5d707e94a061fa9061873e0dfa284c5ad0aa64a046c685090bf24184341528387564a0aa2dc3b7279951662318f66a8af3f04a1e5455895a195482140b1816240cc7df841306fd514e32586aea8a3105c271544f828e01fc1cf83a907ed51363e28f79205d091610381bd048a0792247c48f0c55512e08f81190cc647a2a24c63b0d45511e09f8104a88b11441fb4751813e16ac3a8544388d24252a02d1350612071ca0287caa6db4db42f053c189d64f029d6c62727594d1e0b79346a627105c989423f818608fa089c06502252f4e2cd8bd2a2bf16948af54418b5e4562a1dc2d128751e062d2915f038e1e02a1fc53318dd1eae3d591228fef1fdc7628e1b02fa362283dd32320f6466a9f4c27f27d24c8a832c4a720ca1a8c81d86170b161ae2832c5810b0a419435c543d8752108aa1dc211056550e617d8a82a86f0c14991542980f650a2a1ac66510b150c630b86b8a85b0c04534541f841a0d029f9c31520794f9e80c8a6aa40f190c90353298b624ca23a7c74f099514362a1850ca7c31b147c553dba642028c1de8f80a79b02c47df539da0ae4c8a9c0c5b9080e)))) (q (q (q (ReplayFast.packedGroup 6 0x44f40cb86c883ab0754386ca95063e2672164c1d50026346c31384eb09da13c430c803f057e049c68381e903da094c1248fd103de082c6508d11056a348c061889b1686526429a90d083ab004c68d84ed09e20a3416481d51a0e07a40f6825304923f4403c820b194234446598d230e1a041466d470d89d6020c3868531063e27f20eac0131a360a3427584f1057e331448a8ae300f204dc0ea8cae922b0a340098d1b09d613b427884ef01de03dc657891503aa348c03e85151a420df47c1837e95c704640cb819119d204247ee46458c8a14144998ae3063229e2571caed06162a5253ccafd173a50e45a946458a0a18642c18645060a0c043528a828c8b29e43228aa694f318642c1831914761a94a514a7399aa32ec15f8cd891ef23dc67147c789da24cc63f850515c6004c313861914e6346c18f8a79056e4eb489e87c694f313b453c84eb18d613c40eb8d0d169129ce2768319060a2dda499c58320891f1e66282bf1a0d14162768b3b09da13c411d81ed1a1d004e0098d471a16004c2c484eb0b0613b44998a73066617ec8298c7905aa077c28287c719f529ce19989330c32160c19686a50026162427584f10bf6414c9598ae705b60b5418c81d5169e2e5c17f87c71a0124ce19685dd18fa0b545399255063218642c186a524de24ca539cc7d05aa526430c8583065a1a94499833314e549be57e8d2494e729cc93783091a214ace4998c80a4df0974539525589d613b45718ae70a622b7a843c4eb09de0d8a6f8cdf119d9414e63e84eb09da30e4a1f8c789be3338c28a8cf694fb29f46a34d2d8b4218d495991089a1713b427892549983309462fc4a3188529f668785151a59253e93781068c8b164431384eb09e21864322493389d613b49994645a3460bda1fccd471a4e13d46824013a95213ac27683f921ba0eac32280128f8f31bc53e8b4e8c8b0cd43e343f9a95219fc2c186190c8a37c41fc82dd04ea421ca5643f98c3e16242c7862509da011c022804b129e0fe423088f120a624ca59dc1df186d1916a5480130cfe13b4278821703d2160c85786451676317c2768047129e21cc66781df1266342c66084451a11317ea54855d002616242c185ff083e248c7e54b3b802616242c194a90bfe107c2c886191b6a0b7419694ac802713ac0098c5f28da52a429782d506322cec5c793b914dd37c627584ed1be1004e009946c9be30eac6f84013a95219fc27684f1042e07a42c4859109d6160c30c82dd06660cb419a8db504aa1a9448280d90756004c86e54ad8d4a004aa36d4a905aa2454a3694a905aa245427684f1042e07a42758d0f1a0a077ca568adea8db13ac2768c6b169251b453c54ad952a52ae0e38a18a95313b42758561042e502c2c48583066617faa53d4a3150652961828a3aa9470c041868b9ca773457c9dc90a0a4d749ac0504cd399a632ae0b7815d1955528610b940aa93f085432150878b12160c19c85fe95fb421c184830315f933866458ce5045a3382669ccd31959527627684f104e609bc0f3426783fe033413351f39f2247cc51d549b986e14cc6204ceb99d63382999d33318e9526627584ed168614c45a44c038b6a16e460154959a0a34641168c9aa90f341468f8293197152061058f7a8133187c31286270c3206440c68098a65f13ac276807700ea1592322c4ed09de191263ec4ed18f929ce27584ed14e531f6997853b0a6231f2997c4eb09da4cbc639547b8bbe34628ccc4eb09e2466253ec1c714f951b60e38d04a8d71a141d69084a36303dc8d85465a4ce514e1d48428a8170eac32153f98b0e16342fd53f5987a310429d8c2ea7d34fa473f816b1b154fa60b081771af94f369e68e1d02ee35a29e6c17327994f3e1d49081091941ae1d4906aa79b05f46c553c99d8e3d7c9d7c4c11ed54dfe7638f6509923d7a76ecf051dba08b46d852e38b024b8a9becc9b197205bc67c4ea1806e00d401c8e251b2605bc7505373860e225a9b6c4c7098a3d723acc5630eb21eea913c5a70c5e14e491390c2a6c715742af807ea6b7185c30d90c69bdf37bc1f18f50a6b314bc9d84df59ec23d5c1ee8df4a6ab198c246532b80ca01a4242530b8cce10c486347b5876e1ed2984c06500d24bd424653059b623a440b18e42a52f170ca2952778ba219949b85215873e0ea41fa5033a0661c449e64439a62a3ef421c51fd8a924dca8d2c30b0a791c66185912f0e320a6a895c03924ed443e1cf804d08a6009c1bd50fb862240f2863c04700961192473c8e911ce00aa4f3c9e7095a27ca83ad07513b127264f384b11391426e311932aa0eb0c6c5bc4ffb972a0c3451a4ff987523eae933842a9dbf15f411c4e73888211147394ecf80964a5a3f6c11927f11cce180809f0e661fb261ac1972381249621883b706f24f223f6c301221d11b62e0846c8fa70c0c10f87b78b8a17a23dac5d707fd1dfe398860b21491dd62ce85bb04ba4d6c9a64711873a0dfa1dfc659077d1bde7db93228deb040c2c783bd26f91b269bf849a8d8f196c9f44697a1423e3c807461389ce4eba308c7c50d3518363ba82e68ae31844303860d0c261fb21ebd05d0fa21a6a1e7c3d70ae20f3a321c4ed09d6159a2f4c7d30bd2182c8d245e9a00218143e945bf8606480a2bfc42d1f2514f62cd869689ef195c90a449f89ce168c1d8857e869f) (ReplayFast.packedGroup 6 0x330e6dd8f4f078e3d8a492c9251f0532f67c28f99252d115e22b8f86996312bc94b4ca78b5a14421e0c31507813296273907c993f385c6c281631cf132762cd869a99330c844914c959ab2384c0ae8e04992712ac7a94c8f8cce4672646c8b10eca22f2643c5a10b522102641c8970596256248ac5a91229312e27387930df23142609c37d08c92f062cd902a8ecb190499447358e6a428239dc80b09621ffa395c20b074214842b246d181b20e741f7924f06f9094e016803d1b7d09368c481030559066e32d86d0813b02747a183dd1e7902761f183df1e75016639591811936032402c8765199e2b8c1268d131986032468b8445017e327c30f86250c4e186404e8a950d91027606480bf193e066c67280bd195e32c40b1809d19ae1cec0c583d9219509363b28059199e2b8c64d80bf033602f4657835509d613b4665825305920cfc65e8c9d19e233dc6f88ced088a312c1268ceb0e8641cc669425383360b2419b82528ecb1d9464d40599936032c69b8bc11936032405f8c9f1a121cac0a383a900b2187c312846509092f063958059193602fc5e08d0919512f0619f8ccb0752187c31286190d0611948e2472b833633e202ccc9b019202fc065819b195e13b402c872b0eca136457184d3197a32746728ced19e633d46658adf08920f2c6f88bc08ecb032c69b472b9a6e187c31284d9193a342423240598c3e189422f8c9b019202fc0cd8caf18261cac3b28059197a135c1b88c8719991d9665784ed19e2329c68b84d719962b7c1b88d3923260f2c5e04059896a032405f819b00b201746578c83193a33946768ccb15be0d142228df106de1d043b2846e990732bc26b8371190e3502395cc13096a326c05f80cb033616242c78cef19923294697872b1a620fd46414c8787962eba395c58f0c4a1caa641c05d017a27f48658cdc9827326c06584ed09de2b8c9478cc91a5e34cc6988443182527f62218ce28a2b04fc0d8419b80ba32bc06380c11a0227f464a8c8319962b7c64c8c8f1a12324c1a285150336321c6468c8901da342c1b783fd1a55342e6848c930892325a646ccaf1a12324c1a28a95190a325c22492930f45066e06389fd1a0232546658c990182320c56f8c8f1a12324c28a8c8d008a46c40cd4c8d995e13ac2768039191a24ea0cdc9fd018e34040608c8315be323c64a8ccb193234246498515008a32bc30f862509d613b46858037026e066c93c845b20d608344fc8c8d89ea3232685c0c713fa32244fe80c702b632124fec9fd0182477c6544d0987de341e27684ef257d332e1d58cca9a070d141b64d01819a346259fc1ef040207f459f4cfd871a3dd259fc4eb09e2074c67e4a7381ae29ca4fec0cf019a2cfc4fe8d149827187c30c8c130d02305a67fc639277d33ee1ca840d20de11ba5a3c043008234225a2c1311a392cfe0678d0291ef13b459f8b4711ee14ec5a24ce381da371a670c2171fc5336ea3d8d46968f13b45a38b3e96932d246104a7d94fa24b2665c4eb09da332a66cc4d918f933561c592e0999717dc8424cc784160952662c66d187232fe6a3947b1a6d32ee30f86250c4e18643644cafa10e349a1b8c371195e11042218cc6995f34a42248cca994304e48b44c7d828e06c263cc0db036131ce03d810698df06240d84c6b8c3e189462ec047009611825dfc3a919692d2627584ed18b92bf62c186190d452a560228a9495c713b4277871094c7298c04f8bbe923b24740c6911a95bf081c1258f7a956b13ac278842e94e709343a149fd810e40d2386c5890b06527438694810bf51c3638685830d6e41044d8c20b28151c3630f86191a161c3247bc5330a6230e2386c70d0d0519162f190090a79075630f86190d061a140a193628027075419780128a0b187c27584ed0c3251ac34142c989da13c410381e884a723dc67340138a0a0c7c2c885890a0a29cc0ea85050c8a0c6419885910b1214146da82c903aa004c3138619062e45e415c913d04a62ad40ea82f909d626c44fe897704fe168431a821f19c205848d446458c8a004c30f858909d6160c2788619085e1a0c2fd93c0956b1414164831f141129ce12a870d0c8a351a129ca9504a629ca54ac03709e213bc04780f100551f1e2cd85a118dd1916009861f0b06186429786b70d06414a282c50505922bb42758adf0b4218d40ea82f91432191456e84a30f8e2a541879407154d245610f91a88f8f141450c82c915da13ac56f86350c8a2b7425191470f9a42442c4858322be14bc2fd92548c8b245427684f103da0b240ea85050026187c27586190f8e0c5c54a864519fe33ec165831b057e2bac3428cbf027a11dc08f47c78a0a28641648aed09d62b7c2d0863503aa0be43e349158a0a28641648aed09d62b7c2d0863503aa0be427881d70f8f0c3c553827f043e46a42528ab48593075418a82c88c8b52ac56f42c98592004c68f42c983aa0c440ea8505059209ec16587c705f20cbc198831f0c891f1e009861f09d62b7c5538a1915d64ee429790888c8b13c427581d70b12164419586450a5e1c3412a917912ee13ac67087c7172618e42d281c7277e05bc64647c789d64ee44fe470d89da13c410581e88c8b004c30f84eb0b06186434186b7173631cc540905327710b26282870c83ab14143e386450026187c31286270c320b2466281d5056e)) (q (ReplayFast.packedGroup 6 0x7fc36f491b824603ac224888d1bed244e25e8802921f0c1c57b4903a89a430a230c04b008e10c4331846091eb012c023843125a9236e02580451d7e37341ee8eba918f003c2e78fd10cc2081475a81030a1122f60a18cb5117a198c24248bd828646fa15cc103057122de4e989d1116311a44ed48a98a9a3fc2451c00f1f95225e0079282912b40c4245488d8dae1d14055800906d9220e03b80750ad121ee00786210d024b0c10b91068d9f18bc31b8b2a849b050c1264527801e4e448f843e5876216e41f242338b3e087412e8232888f30bc0e386390b4a09f410f82fb088e457c9df877b089b1e147db870105ce058c11c4447888e30bc2d28c4305c247cc17d821f04fa071c31c85a50f9a1f2c3e286fd0e2a3edc11c829b02c60b9a223c52f05f6087c13e8c2f038e18e41468013088e4fd4a4d85af0b9217ec12b827318a2076437d86f90e2a3edc742829b05ce058c6c944478a5e0bec10f827d0d2230bc0e385a50c7621ec22686490cc6198460d8c370a6230f4a158acf26462cec2e087310e5e1c6c82c8ca5088e146a226c27d0d2218e427380130e261a043158fb7085a4c8c3678acf0cb6197461b8c1b0baa1134293487b85f609f461781c70b4a188c43d87130def1bdc567487b8a5e0bec61781c70b4a188c13c861d10f650ac9fa87131f6e428243dcbbd185e310c43d8a8b188121ee29786390c4609e430e8683058e1294a0248759c7205bc6d3486581b246f242ec00f0c4618a486393fd005521260948110908310242028b6a9073003c03f9069042a1a0a412c00f01ca025c8348682903f16b42a98ecc900704bc221846f0f821e8a3f9c00f008e422a3b2c453009a009c1bf471f82060ccc15982b7041a06ec0e94237843e08dc99146c5a8822cba358c54b0bf107260e493228a1b0c1499190571efd0f067c69322864b0874180934d0d8a4c8a149c63705fe4ed2147c637234902762cd915a80df3bfc6cc82311da901b6110846c801f003c1918802801f003c491406b8b5e4332030c1df077d00e604e8de71bd20f6c6f240378b5e172c2fd40358b9a105c90c40158602071c9f090a0801f20e40308015051e00d401b800f0782071c0364037912a09744124035802a003c147806b064a01bc13b8035007200dc4128ed51b3208c477f83110d6221ea01bc06b002a0c940378277006e00e476a8e2905260a5477d832d1dfd0f06035832500de09dc3b28037006a00e449f8841111a097476a8e291b320f041498eff1df60cec0b78ea6878300dc01a8231052a3552148c2fd10550a3e6728cd7001e33941e080610b8a21249f788b68077058c7414015802a003e007891a802b005441c8037006a510401d828f045a369c6b4831105220a4c1968da0852301842e293eb10e90a3e41c801500db00ec01c8ed906623a8201dc035007208aa00ac0150a1a0be401d9231288201b4037828f05be1c7a147c03700720a3c1488e248e3f00dc01c8ed7052a38c2286c03b2882143443a831b0fe5143600a8301107100ee00a82f9001e00dc01c803b112e040c1598fa705aa22f414b89588077003c00a8839051a4dca00ac061107208742ee800f002a00ec40f88db128a143438f894a905709f48d3471f801e256432588970b8a320c13d871e903f003c01d8015112e20e401c81c7103e3b5419e8ea0903f00e476c403b802a20e401c876500763b6448181c7110500ee03085c51072087400a8765001e0c4401d888d191a428413e8731234e3fbc32586530482250447a893a80771a3c03085c51072087400a8311006a00e401d85a5103e1ac40e38c4b1b260f0c76d46b180c208742e288750d624d3240fc061043a171443d88a318a21ac635886f8802b51040308839043a17140078ce5243a22f2007c01519ca231c25288830c6e442c0074061864a219200ac32510ca22a4007859b00230c143db400f921e231c2d383250076003c64380110f16220c489886510720c24325939a80230c94432800f002a2104412830b002100560078883289a3e42007c325001e339400a885d103d0056463800f19ca169c2e28015108222c410e85e8802b003c415830d00235134862400f80c200440078015074d321e31b888290d317248fe482b864a20ac17c8cdd190e207c3dbc2210f6d20ae01b803905660b54415485d90d2217431fc6350c7d17a618185e88a1b16b42864ce5806e00e4081830f1f4d143601c803b0a1920ae08180370072212414b8cdd1f4e20aa66ec30f1055333613d8ca499931c14a014c999ef240b24a9c10321f918fe32b863e921316bca2448fd8606501a1e0c03700720f0247ac1db2169236e01d89450f16254a192c3251992326401d89030eca1e2c48d890f0b6e20e464c83191152134618693ea864b236c19284d112364314186883889a3231c64c8cc9289216bc48785b7107200dc01a8039013e36dc6c98d69038e059c7d98ccc864b236c192849d2212129c48d43259932134440187d71f1a0c949f68838864b0c9445448db99321f147bc8cdd09a3236c83184d091b723f425784ad11b623d440183b708623e0c1bc9027121133763e28f791932195c8008cc9193216cc2db85c30b7a243c46d8909216a152420b85f90c02161412583fa999b220c4548ccd2171335e14b88a8999b220c18988a89993244c64c829709a1) (ReplayFast.packedGroup 6 0x162c045928a8ea313ac31e862a8e33050c9434717841a0ad237fc6610a8a18f434146fb873a0fbc9644615860e2be22dfd2310b5e19842a490ad067242222a0c5c90b5e165227ec5af0bfd13ee20d894287ab3e8404043cf813e1d4c37e8615079d0f460d381a300fd0a6e2d586fd0ea6027c7e141a984ba4cea0d2c0a3014a007c8b24187920e00040c382f9034a0c3c48c8031005e06a414d85a907aa208a14dc3d109f613f431b8031005e0a6c87644fd8fc2224c6df85530b5a226c35b8857289a1a6a27dc031005e20fc44591350c6e0a6e3e5871504f60a6a1e8c5dd07a21a6c3e686fd006220bc119831910bd0f5631b827b0e3108e62cd918328a90696483818705f200b4018823911a220bc45085a9034908e60168031006613ec48c85a71a5a1a6c3e687530dfa0f3c70b83d5080215f411c883f1066154c2d6902289f70f440168031127222ec4a8884d043e167426e901b04710f4601680310066169c34d87cd0ea61bf41ea857d047220f426e8846834b087c0ea869a830f0be40168031005e0c5418883d11212512487585970e2e069410f82390df61bfc39b86ed0eaa061c27e84fb118913f601988891f0e24d227dc033005a4ebc1e741a5914222b445a81a5115d0f4617c86a1005a00c401988fb118a20dc44088a70ea216ac10f873709fa3e2c48086ff0eaa13741e79019121a10041e888d8834b069490684dd805a00cc72343d18aa6408a14cc0df084908d6a1484dc83ab4c1c11c41a98b42389467641a58b3213ea079c1a5035201fa000c9070f26000448c40a981ba09da02bc1ab21c202a427140019222075400080570646248202bc057103a241c0198caf1f120c8432f880d0c7a1a04341847f08ee0b5488e838101e6201c01788d910c60dac0ef8e2680af015c406881d0ab218f44838033195e3e2411a83810cbe3e2431e852f0b360a641e8880706d61ff21e8c033195e09340188033005e388c2838e3a81e703cc99b4299863a197c19091410d0a0b1c19a84df093a0a641e887f0853300bc42b885b0c6e09ec17f829887a309ec89b42358cbe3e242a04057920e13a402b865f064608d41e88553102d150623b93931026512a11ac65f046a0f4681f893c846b0c8c32f863d0d021a0c24082db102e1e2c2d685cb127e17e202bc68d005a00c4019894712aa154c2d680550d6e2144477887111aa16a410e83b127661be43a6823526360f42000c91103aa000448088d900aa243402b88008153104c45140578636229c81687d71f1a16fc41b40558aa60fca000c1d500022402029c4770ef10006483891110f20dac80787db0eb612c43bd8ce50002014c1f288c480a721ac18f881680032444483836b0b7a194c80787db20b2145c29783d903aa0004029805700aa00b42ee878b0b5a1adc2a08dbd0f2236b43698fe1015237b243cc77b11e51e0e12b8f9a8ef711dc23084770cc6453431e86850d02156416e82db00fe34240198caf005a00bc27180df1ad203cc86b41d583aa24423bcc66324450756462890710f21de42d181d50e6e1f2c479914d05d222023bcc5a303aa1e0c3aa8779094a385a3bcc77911b2168c0ea87830eaa00b401984a5079e10049b288008ef3218c31a85a303aa241c32c877b0ec200c42e081df0ef2146c1b388d9006a243243cc793123120a623384de8f27244431d802f094e4194875920712125124353859705f20c4438b8793114221e446588e1119d1c5e018802f104620fc414863904fa1c5c27e4793805e1e4c453889b12aa251c470c53104fa31ba3c9c5bd0d1e13a401888a7043e3e2c37d86f90e6e3edc3c983b111c213f427d889291c3222c470827d26ba4d9a27dc031006614c427d4e4788120f3a27ec031006618e427e4e25a11a075270bc02d00664d2a0eac031006618d427e400f801e07526fbc00f2361026600780989bd3003c9e74de7801e4d8a37ac00f0de937960078ece8873003c21c4263801e098a6e6c00f269136fe00794608a13003c2844603801e180a6dac00f289d364e00791c29b0b003c8774d55801e4fc269cc00f282d34ce00790149a63003c7de4d2f801e4c5a694c00f2669349e00790169a47003c8404d21801e41c268ec00f2599346e00792c69a2f003c9744d15801e498204bc00f012d344e00792369a23003c91a4525801e1492686c00f2371342e0078e4684d3003c1344d09801e437a681c00f20a9214e00788529a03003c83c4799801e1e6267fc00f20cd089600782248773003c1dc4cf7801e4042679c00f1ee533be0078fd88057003c015407f801e01fa672c1df19c928b6516830514a108b66d3822d1db133b631a900499d71684318902a99cb0efc809900e99bb07ac88e820b0d11335e23b84da901f06944074cd5886e10c41c14ca59dea14f2646c00f0752417a489c3951225231e46391b2912b051c44a48fd8b5223f200ac21f00290a4e13e8292990f010c66a4c838c52426a1abc63106ad31be2d28cfe87cb10141f24c51827231ba1a7c58b069d1466317851898970e1c6814765873e1d92219c43327f92afe2db8abe9677040c88b4a8b8206443215ac10305690aee08182ba856f040c15b46478206191a4acc18b2479252e08191a2928b196c82d49418d1e3ea23c0c6390f0124fe20e91ba927716749624923801e0eb410a90788dbf))) (q (q (ReplayFast.packedGroup 6 0x61e13d818714560c6c4b24187830e076c5bb831b1375076e03881db0fb63fbc848883f16ae0c447e6936f06322ac20edc06b16be0c6c4de418780e21f6483f87db212201ac31d86610582061c5af8bcf105e0c448af86a50a5e16048448529058e076c12142c18cc218ec2d8854521e9061e2cf866100e21f6c31d818716ba20bc18885b70d4a160418c8ab104ba087489941878cc201c43ec907f0fb63fbc8488f790c76066c8af82f90a5e1a948448581058e14a40ed8797030e090e32b82c0830f20bc5b28321152d01c60c380711f122ef2120c531277106ee0dd85108337169486a418780d640b45db4071976201ac038863b030e09f417d821f21421cc47db86fd03362e9c2cf8241175a0c8432f8aa921aa09741198ba3038a1cb42a2846d174909060359425174d066e03881870a1601ac0cd8bdb064626f20cdcbbd080e16e41908aab0b3e428439887710e15061e0c3850b105e2d94191899e830f2d5418d89b280e3290c0358a4700e228f40c38a4d095e51c20c3c32312c901c60388f89149901c6a2a902714822494522406b8c7616fc91885af28820be40cd8241030e01ac1b285a308ae090c52288311486293433d9051095e12b451e8071148119ee2df836524620be40cd8241030e18ec2d7944100d6115c12187d71f1a1e94506831f12c9115e2d182f9143a2c245828b1124063e3c22b45a38cbe0cb4342445790fa414425784ad15fe2c0c038c0711f5d0d960c3819b121248c42df863b06ca115c19686890d0a14bc32f86630d8a0be4a2092030e62417482c87df286651042d1870920a212b4546831f1325168ea208b268aff12bc8ae445786ca19ea038c07106721e344514365a4620be40cd8241030e090c31c827d00d616bc2df863b14aa29641b2865b14c2115c82887d71f1a0b940a689690b4615fc9c645a3949e0ec42df8a5900d60d94530863b0b5e061c52a845720a21f6c120819b0aee0c7c5074457907612bc2568a4f14a625a42e68071076e198c27d88a30d09090e13e93b9214214bc398872f0d12424438a82c708ad061e12094410b7e061c0cd85a30cf61be433d819b043e090c2978187288216fc57f8b090e061cc482e90590fbe1eec581847706ca2c1458884af20a11c0e918819b05f23fda37cc90916262c9c1d885a5043e1a449af874d203250ca33dd4411441168e2d182430a5e090433d819a8b471be439887030f1216fc0cd8241030e090c29793b90b4629143848a0c8b471a442d18a4f141e29641d8872184424d8237cc2430a5e09040cd93b924620be437c4703848614bc120819b277248c417c8f8d0df31e94507867ba77215ee18f8968883719ec25784ad1385090e121832f24610a6e269943c848748c42d78909065a4224331860109a63f0414d41878b5e48c42e68187065e17ea0c3c9090af6106c2698243033609fc0cd923105f251042df86f908fa061c5918b271642087c1b282e3165e417425687df20a11be6a2088871bcd090e2978241033609f49dc81871076379a0c3c241033619ac91885bf121212740c385dd08fa0d9452c8a5514c2294c32985bd095a25a4828831f141e0884121457b8b5e48c42e6832f0bfd14de0118029044d14d6013802905150fae0ce831f016d0b1603e80790909090616285530482207a162c2c5185e0d9648484a70c7648c432f85cb241e2164196832f0d0a515c27e42c58b7e066c52b9441184e1cd4592429b8c0217ec2e6943c848316bc31d82411f46242425394410fd2076403e807500f20b6c68984850cc64222120c909094e51042d7923104821cb49c383650d120e8c19c86008483090419c8fc70d1200a497c42418c0217ec1d185cd06ba108c014807503a1066e91883110b7e2ddc484849d05f2066c40f8553219e07141aa8241145e2d5c14d87db204d09060cd8553058a48c41888b7e833748c4188819b058a2dfc0cd85af0d6e48c418885bf16ee0be4a20868f0b7a2bcc5178b751536077c5ab821d038e4c3c7c583b10df22d9c38185cd217a0902162d231065e00da0cdc19b24620c44a20827b15e5066e2979231062216fc5bb82f9288218ec162853503361a1416383eb226e2a143c08aa087d744dc505419b858a16fc29a8cdd24620c445bb94410cbe198c905852f16fe2bcc5178b7515362dc43478639038e1c840ef819b087e3b42128c25107d61652162c2c50a6b48c4188948c858b48c418886750a5e16fc5bb82f9288218ec5798a2f16ea2a6c38485a5038e1d8438942438fb241fc2bd87db20b23fbc0ef870905820b1412082430a6e14d4093904c90d710c4688849a90c717343f2485f844217149e9485b8346069c6f348578506074a428c1af035a21446f3847f09b2180a428c1af035a344c6f3841d247121360e08594908f08843be484387761bd241fc53122bd20f60e982d1283d20de0b88d8a8f7f17049cc47378f7e132a338c6310e6e1dac27c8671038a0b1c15a48338596194433946a98d4e1aa430e9172905f0c7418d89de904708743ba481d9b4e205e9768f28902725bca12830112dd146e38d84490a35203603d9118900339bc1e38d6a8ffb35a41e38e428fe3084410b82b88fc3167420493748f833324a2a4793856a0a0c0f24791805a03247ba4473825211cc3e088488ef712bc65e477989d20dac421408b8b0a) (ReplayFast.packedGroup 6 0xe2493d4237872a338a0cdc5071d69061e0758d2a81630af423c809680e3051c242406b859630e200ac0150896208c00a865f064608dc03590890a5e0c8417c85d113024c8c39890590e12275a035c015046e0c4419189a2802b01ac11b8315002a2cbc11b831506222bcc3858a20802b08dc18a80b109e61e0400a8237062201c45298655145e0be4415857b141d0056058806b002a08dc1888823030e1e1438089a316ae503c3d64187a2be20fc297844716ed0056411806b0162061c3308241002a2ed20c3c5990c7642242978186816301ac038823706220be431d80b116e228bc5bf8b7521d612742d885b70b3e129c5ab8b73013e1024a2a87db0ea61dc41e7857d058502c6035882300e208dc18a831105f218ec348827d0162087c0cd82c1183616c487586ff093a30dc2538bbd184a4c9c4188acf0e62277c173814d09ce1de421344e7983612ac213cbf1076e516c7c983512065066e038882300d61d84058ca5714a62984875849d094e28fc52a84ad09ce102429790c9084d01ae11b831100d62de411b831500d62ca411b8311062a01ac892882300e20be431d8c1514b630f410f92030e6241747db869720b21f7c5f580b11862198437f819b185102c660a865d0a2616f482884ad0a36276460f81df217e2b241db8437016120c61608c2508120f3a411c32d046d0a2e010828a903b06fc0f44813a642039a3f4c995134e25b49dc89ee8a6b040429a837e8eeb087420487748f77068c0a540d781ae01fa3cbce1d1c1e05746b4478d9d221cd60ad8e428e3b3aac78984c91e2118e6283920a80e31cd43c68070837709fc32b871d224501c611b832d0e6a0c8c3318237062a0c4431d90e700e2004c0dd82c080e3198c844852f21ce18e439a8071046e0c54188806b0c760c7c3cb84e714b62ca49dc8c2909d606ee2d881ba8f2f29545918c1f0f2e2b0a0c3c27d030d139e27392048c731cd4038823706220be40358a2f16f218e45b9840910461eb618f8a9a8e6b25a40358237062201c439a89a3062a26444ec89df04fa0c8499389808e6b08dc1888969134608dc18a89910cc608dc19690890a5e01c403590a10e621dc439a920513b11cd610f823705f201c485087310dfa3e2c0e280150cc618ec196868508ee439c18a8311183a13ac2d8851123e214d41ae40718e6a01c44da878d88ee06ac21f428b803e0a2a39ac237062a2c02385c2f9284918e633182370c7611dc342833b087f129c26f43798092082c03f42899c96056c76441bba3e214d4992835d037508de385823714420a2431d86a7094e08dc39a8fcd14ae1a942cb85850b0212740358a5b081210fc81c8a6106f214bc2f3d16309cf32643ce43798862198c34084670cae109c80184af0fb6126c4b48a4f0ee20de48b1853114b110fe13d82890c761a9c25382370e6a01ac52d84091f9a295c31c84e7093a294c2f3843f14c20c8c4b4443f8cba1a3c80184ad084e1f64233907f0f5a1a2421f91548bcf08dc31d86a714a6197414484a70e6a01ac52d84090d4a165c2978969064648045304289846e18ec35384a714a908de31d86a7094e08dc14485e700e21e3400a8b728f1b01ac11b82890bce18ec35384a700e2005404f83070f1a2de22f3c2890e1601ac2f38aef16160c043dd942516211eee38583231319179e2f382890c761a9c3858af3013e0c04a19878d881220722f3c70b00d62ca2144c06b051213d61709074851318ec35384a705120c6412e8ac30512097427a870b08120c6418d809f103a0c1c4bc44f5851218ec35384a70e1601ac0388b0b04ba0c6454342898c761a9c253870b051201c418d898c888f19848444289905e08dc31d870b0d4a165c2c38fcd00d613d41448447165113d611b863b0d4e1c2c35285871f9a50cc144c1c7060e027c14493211b2a424c6c74237846e3f34a33444788120f0e2db86570bce401c80142379f9a01ac614863b0d4e129c3858fcd0d4a08dc2db844709ea0f0c03846df82621b7a1e1cfcd0786243c3c643c38b2e3f3417d821f23563ca440e83c327163c7227acb0715ee13d43c644478c761a9c253870b1f9a111c5838409166d111e20082370c761a9c2538fcd00e210242028b8917f209f4993881326ca2b5211bc63b0e161a942cb8fcd088e2c1c57b8b4309ea027c1908a8f04ba08da223cfcd0f762b14190844717251eee7e68b750c761a9c25380710f2f09f4993478d813e2072144d1e305ee075c31182890f1a4624904478d860e071c7108e812486056c8c08e9e83b3076490582db0d11109e21394708f0320bc160476185f6509239ac70b00e22872397c5bb0b7216d455d472d8832104c03f4715a39e3d82389cad9080a2ae2385c2d50c761a942c18fcd0d4e01ac3818713056e1c2c8a28689085e08442b2802518e51c4e3118283085e4222385c703249609340a180250cc6074c41e807d09aa1212381c2d523fe0acc126913e8df3369471b816f1d5d13d61808a56846308c427a8a568d8b05d46be467b9d9636ec0ae8e9a8b4701dc03e827688e7110c2394545a546126a236c45716da2e2a22bc84116b6101c5aa444d9d063a442ef8e9a86cb01dc628849a85832cbc530844716fd090e26084bf1eb9076e0198031005a36420c3c21f05f6071c389915f089a31ba038c0710fae3e340c390a1147d)) (q (ReplayFast.packedGroup 6 0x7bc037912121fe3e24318828d0cd621c44408893138200e44e681a10de21bcc3929299059e1eba119c72f09c2124c2008629057207141194b5d89522a3a59bc3310f2d2c161628fc104ed25fe00a831691df066405d4881908222020eecfc128a501be32f8b37063a2d742ee8321160a01bc191833711e60ccc44990ff04920cbc00a8a731f122d0c318849d12fe226c25484b511de0684379874703ba22240ba8171080a1e549348d5c83bb00e444d887112861be4202929907b626ec0ee8eea91df26544774b5d874a0d349c392f90c7a034a5aac17502e235a259bc06f0f4f0cdc547406f80de2c141908f89064602ec3d3849d063a005487f8631166e25fa5a1c4d308412cde00a84a909a62734554867f16270c5c1a049cd845623ba3d3c06f151d08ce47089691302097411987a70bc926ce25289b480df2c1422585890b023e2432f818d028e49944d983ad0cf201c407f84d5063a0cc40d7931502b234340109325085e01ba4d9cb050896162c32f83350d06186c0c69185131f1354249497f936625fc4c789a1139a16741494b0596262c1426a8701002a0c7418b4b13931a2c16225858b092d250e78f8943070e3c6a57bc2130e152b0e7378eef057e3c42037c22d00de2592389c45704421c4a55dc9c312a22ac60b989f8955f36ec765816f1c992aa6505816f13f12a860bc8e38952f05fc7584a8fa79a4e3a546c16f1b312a16143802a94eb2544505817713850bbe04482ef02b129667608a539b6205bc7214a4b9d5628f672b82bf1d4515ee51e857b1c9205847074a47837a07924c5c15b02e23a324bcc99b12372584181898a8e6b2544226873502b625e2420c0cd108124662bd891b123128f62bd815b02e63a5a2bdc57b1cfd1e5e3cb8a3d216129160b181651b4d290e706817b1af528f63cb815b02de35f2445ce751cb6177c7374879911621e2515c2d5056928861908276941b3ccc74b81691b6d2466799815f1d2d244648c89111d5920e606e8838941736646dd85df1b6127ee0348065091527e64fc8e28901b203424549f99c9a177c72149ef82060aa434149c39ebe3c242ef8f6c932b270420289b493270ea4215498d802a12a23bcd3cd0ef125e671485df1c991e363c68ec092df255475347798ef23b1a39ac44d0e6a25424aace2902b63a0a4a8cfd71d4d246e0b9817902c23812151c2a321ed02ce3ea80b30b0a008c9404831803e20c40ce49199232246c6d1815d1d1124660af8179123120767e8881d0571215e15b88570565251e68e82b69287377c7938f1f1cca1a5c7194871807e21c249fc3a50695236603e88d8927b0a0c15c493980ee01cc2444935875a15a446cc07909111ebe715816f1b351de63d78e0902ba358a385c14905bd1c063bc87010e1635b4700488982e205d46af43e191b222242cd83e10d3524866698c8b195632140ad8c88923705dc0b08d7281af085406b491982ea35da488cd8702d239ea487c1311fd52436488890d121e354c0c08e18922324440ba817102f2358a488ce3502e605dc6ac490f82fe4d1c6c3490d9b024d1c70948af8a7614e45e64893912622ba484c13d23d518c61cf83808b33087c6f5456d8b3218c490b856c920f16dc601490192c60bfc4ba48fb933226b417d89728ec31d8461048f3827a49f2477cebf1b960f8c75c48e18b36167c52548d998e231ec63448d1805e00cc0168d5a918b07448da88c4914322844684871808621c2457c8af1bf2049c708478583de07ac3c248d586fe517241fc83f024a04c472c85df1cc1228606688a091a3228406880c91b05232e1fb839f1195233e46789fb0a7227e2467c53b28e520fe09281311cb9034e27790a6810f034c043883f016922ee01f88ba9197175c1fd83f7076a0dfa445c0cd111521e643c888a912704ac449487981a221e2462c4f10c5522ee020803d1b8122d6024820700fd1c5604091971add090e12187149113222461048af825a04ac0918e50915b346431540d7808a035a1c6c8ad1ec60e347a848ad872e0e247ac48a7841a084c15948a19142031c0678d96914335fc0658ea4910322046e480bf1afd226e44d88a1019603146a448a19b0602fc6e5489b818e033c0608d4c8397072c15c4893826204946fd488ba32a44ec6eb48898a72316a443c20d04260ae2440c0c70182352a322c59b0c5e191243ec283050a347469483528bab17549b847138bba49143898aae90f3030c6e545318a7614c453a4871807a370a420c0c30192352241fc329016d04ee09d927c9077010c67e4831827a0472411c63d1f451f4e09e848a8db30f7484c86d918951ea60cb913c854b040c152862a8f0b1e143d4820103e63b9a3d4c7851dc207dc77c478583ea080c0ff8ee28f033ba40f98efa8ef31c040ba87a88ec330e4204840717511c2e0b281691aa51c0673b8c948d2f0f8c48d43c997f62dac3638ab8878b0e241ed891a857b0f8c15e422d845a0f246db83c51b510f261e383c91e9508b67a38db107963d7a115cdf507be0f6c6f6406f80de08ac116403b807636622f4c56107423fa4923439b873600aa2becec70302362a2bdcec702ce3872284c63d0a110f362ce87710ea60f349a785e089ef0514071889689cf087c2f444479f6e3de413f84f6884f040c9d042e78b521f4a161d139205d0af605f891a8483) (ReplayFast.packedGroup 6 0x31fc297827f063e0b8c9ec8aec8fc70bbc27a87e294a746046db47e39746294c17787e297470bbc00a8c3a94a70bbc61e4875a3ea111c3e247e396f2296c4ec82e726051f5640f863d0f160a8c880473f8482395a395cbcf1c6114c62988a8e8c770dcc01545298a52304a2b5cba50e56101c5d643e187c2294a298d2dd0af5131e081831685df0cbc17744b98952125a1f0c4c11c9605bc6dc435fa7920d7c76084bb1ec10d7e25c84c71d910d6e31d848c85df15ac17785dd06b632fc1d4873f09d613b42788015062a075c6a394950a610bbe177856b0c3e0d6c65f83a906be177439f8cdb09d613b430c849d05f2119c6a38c9b0faa0f845d18cf88fab05bc65c435f90ea32d21adc5dd0ad60d7c30c858309da1f541ad83ad265e1f8c03f861f0c4e00545d892710fe2149c18b4bb18bba15ac1af86190b0613b45d887d4975316147c04ba588121caa4f7c389174900ee01d8e2890fb21f48a5456b85de27bc5d483ad0bba4bc42b58079027a15a433484a9069a10c434f86a11796144205bcf811f060ef405b436f868a0e1c1b7485d87da213442e4bcf82de36825e6ceb70db23af25e5d1f1084e43da5d8c01527a92ea64f78ba9075217747d54ba993de499c55883310de92ac680f8ab0974f058c22646f594161bd4938806e974b1e8c44686e697470cec3414afd9b5205bc71e4ab181422a360468f8094772a3471449ef931a0bba43ac9ef23111bd643a8950875f097451d42ef8bba0bbc37a8cbf265e2bf46a0904f203e49c49578a8e85df0bbc1d78ab1075a4a52558cab105de2e8c933901e97470ebc17792f1028615ea558c3af05de4bc40a18a8e94eb036c63e43af85de0ebc9338c7d174629d4177895113862e940a18ab0974b25444e1926725be2ac253acba305de499c1d78c7d14e92e8e17785dd1f2e519255dce490f4639c2177c3310dea198c1d78431049a2aec33c857b05de2a3a5d0c5b719491c7e197871e8133064c04c44fb8b9a13ea0d4c59f0351231e02488c69727166c9c04b6d82464792444c0db11112d9609f8c788a8313b42a04b5f8c420932219c0451bed0ed61da8432904b0ea44124b5d82863f9a5a0c5b5244d2afe3348d849553040c6aa472b980210145e542ef8c5603fc177471380fe34743f843af875e1c4c92680f48e270ebc19d83af02921c4c978848d07522aea389c6f5075e19fc55d46f58bba3e5c21043af875e03d22adc63d0ab61a0a22bc21103850d361a6928908c90ebe19192710bba0be42188f971fe64e9498a8585075e108437a901f255201dc93386632892065c18f846506fa1bfc22b89c30e562aa222bcbd3157e33042ee842115761cac56184570e2646aa37acf971fe6161421892710dea2d743518b410c2e06240a38fdb08c92d762ee8421151e051c95292f113851bd67f98585262a4e9421888f50cc6512437a831696873084a458c24968349c454743d59b6e39246f983d51ce12aa678a8e71057e3bca1eac3d50f452a861fb90a90b1e16241fd4a97873e0df2001c0031a5529be2638bff094a2e824e6d01f151d26fe7b08f6f1e15263e537825d15b922be4d989dc816722bc059496589de13b42c785892501250e96b81a0926b24d44a18e7d02f23a524a1c15f02da3b1249aceaf1d16058479849099dfa3cd42ef8f2691974b74486489581b243a2406d3e91d8e36dc0ae8e968e5f362c1e58eb681672d045e840398bba02cc39780b30072050c406893925bd222669d91e0901b02cc01c814325d6177487f8935141620344a8927110eb0574226480d816600e40a185dd21fe24d49758cbf08c613543b3824d0c4212523eac3ad057b491c2b040d792ca25f44dd899f137e0c0c03640b38896162432f824d0071022616a8340810f038c26c9452807300e499e8087007243fc2ee8089016645e415e40b3810e00e40598939203d02ce0598087011217745a190ff126a1cd2044c039010e02cc06b901f016615ea043cf890072021c87f8631064617740448b4304562702044c44b0b1600e4191831d092e022495a815881670cdc01c92a90bba1f5487f893524e60c8c44a84d501651f5601c83230896162c06d8147203e06c426a8496845708ac6f78df48f5f1ebc5508e1c8f5f05cc54b46f9818a03446ec40d7a396037c27040b393f2270c0b3844c807300e437c88590c42177405980d71f2902ce87f803906460c8437c88590c3e175c465893901651be601c86f90bba1cbe19088d9127209da37cd0ff007217742318939126a1be439780d700dd1cbea0d937709c11be601c84630bba43fc49a927309aa282c4fc817d138514c62988a5684a309443ea40cb8192032c782450790ea3ac215ec8cb01af0ea4269880c80df2aa44a8403980de0b54225806f020600e432f858912123e2487f83210c6217741598683167608441d685650a0e0c8c397834127fe51bc06b889b0df2250c4448dcb1d7e3ae46c18eb31caa0af470a46f98df21ebc2028967060226823d7c9650602267a37cc9c10df20f7c1ed8ddc8e5f112c32f806f02061a0c01c83ad056e18a42c5898f00e109066b5816f1bfd00e6197803884670f6c120403985f201bc081844b0b12162c87f8f890642197c2ee801505aa0c7419183310d0614bc1d68b3711de03fc9a8815925f2005c5ae84b5090208cc5a180e700fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12a4938932b029a054498a84391a3a0ae40e281cf1846332467e81d48ab704ec4e18abb26563f044518341063625fa0eac55b17122a7c5198b5b19da087404f81d48ab7156c6b18ad48ab7088485588470c6a1cc45e4918714ad04ee18f8b0502750e3638088a701ba49aa09dc31b063e270c09d83ad0cfe0d047e08485027a050c1c6819d22f21e5a1c6c2f9002a053460f901f05fe4f342cd81dd0d36182c30787c51ef2400c56e90ab171d04ee4e1838d0276156c04491888ab700541e4c4a9123104ee1c6813b065a357a1c6d27113863f0460f901f132601ba17fc55b18cd077634d87c51ef23edc1728b8f205a2e2a09dc0151386077409d813d02860bfca0a877885ff077409d8143029204f418d831f002a270c0a6819906820be41c686610d0618b417f89bf183d0bfe9538d591702166c4a889f902e6303c8558ab915b904ee4e183c90cee19f419682d5027646243808735282a24dc6ad413b86360f24196801505aa0bfc16d813b03323f046f289091ab2222c6238c0e87930c6c18f801513862ff41e4941506820c5c08186830cc22b64392c44d12a2057450543c997fa0c6c18f80150cd6270c0cc887906820be418b828d02061a0c33087850c622b644a8883f03421bc439282cf04560f221c6c89310f21e143188ad910e227e44a8802f03420e348244bfd86360c7c00a89c3186a494c1a0831702061cd45fe868297032e046ae8b8e98cb12a4486477989521de2292c6270a4a1b22623c4491e492ff63308ad9988e319456c8bfd19ca30c24e1c3371386118a484cf2712123c8c6a68de09387270c55d80709387352c00a8071075a270a6b5c5cd1292359490a86029acb16142c585f89ac718d43d54d5f9aa63e4a5b5c103056e188c3414ab989622dac3db8ab89abb12c45b54d5ba3d60474278858f003e33ca4e1d2a5183e12a44e14d5998ca311c2588bfc9aab12a424a4d538c3618843414d4d87ba2ff26a5c3a900e12e9e4fc8ba7141535262c2858b267d350622184411ca534b60fa81ff1dc9346664e89d89a270e8492b83789833306461f4d1197da11a45f14d098c4e466415d4cd3946e11a4518490192022eba590c07b00e610a2531cb7b08d22dc249acb2108d22caa121ca63048624d2531c2431d8525e62ab855500fd0d2e1d1834a85f70bec4bc49f787ea4b9c1fb49359d9212f4760490188d22ee217dc90105f60c244d7491185b2244400a89d3044a2d0a488c91105b2334a488c2d914c624d44fb9367199224644888b4b282927de9b389f6926b298c49a4cdb9a4e0ada603c30312d9298e16c8d09087229b4603828319b62d2c66493211e623cac6d18e690886298a684c2d913a527de20d89f6971b00545a14a6d94da0c341828a3294db29b41808b8c99fb16849c44ce382ee3ac266dcf9d1685334e11289d299934aac61142ff98462dcc17f8b22997b04c40928e5e99573d9473884451ea928d625189dc8afb15f40ba81791b6d28963d78ec702e2392230aca250c2a28d2652c3b7084115ae2b58bca992b19841a74c89959611a45604c858c6a18dc5924c7b8b4647320e0c1b9044e070415a4c79a27e188c7ce4c7587460e741a94ba58b522e92639c5f7068131c61868a1a97bb2d8c14b8bdc8587285c1618a7698df09541954c698c5e454262dc58704a930b65cc8fb515d13076a118aa4980f3714990890c844b054c1124c03983630062348c40898b15ac63244b7898a4dfa16cc4b717fd0b5e16c82d697ff3b1c7b284bf1ed52fee1008f74898b4db476184c31d8112de25b8ec9098a3d9a25bc4b709763b0a0e5c2d1039521f6081843110f92fe614b8c3c97b716142c585fe97a72d249e04bd1a2f2028c976808d07f5250e7258db902de3b220e5c2830395099e13380cd12852f3e632829717152ec65d88e1b1b12058c73e4bcb97b6100c6034bb19762382c0ae8d64976305bc0ad8d78954351145504bad957651e2359d0a11f1e1aca56dc5cd07fd2aee1d683a90c012ad616586c694bf31fc2ba8c7487a700541e945278b1e14947c043d387a6189c30c8a5f0cc623d429393d494bf0c5c16a83d30c4e186433193d524e20ae455a868292bf417495d4949808a012c1fb4271a14a0b8c10f895e84d709ac138807e87a70cbc1e947e3894644ba3a0c63716451696176819c8ab72e347da8ada85af0b5c03f43d38ab60f4a2bfc9a3132226d44c085a70525156e00a84a927550f4e00a87e30952156c1e986790cc60bac8f8455ba20a3fca1e9c3d30cc61f8c126801508f60be4254897f05aa156c2bf85a514aa2dcc9558c1d0e4718d447e45a5a70e0a34335843b09463c247a58e491e2a07fc09682cf0e461d043708abb08a63dac5d68f548aff198c08182d50d06152400a84a918462eec52f8b7d185a252410f85a50afe3e5c5f74bad895e312a504cf8f22ed1f5648a8ba523510f4e33187e3002a11ec17c8cc114120c3c6218bad0c0210042ad8a61165e2ef461785a9226a027c0e387cd0ea61bf476f83d28ab718f42d687d523de156a5d6c015198229845979135211a14bc2a9915f185d282600a8cc10cc61f8c17c8a0912fe040c16a86830aa612a45308c25177a30bc67687cd0ea640647cb8bf0974b168452b4ba380424f8a504c7e3002a0be45ce897f1506087c50480150cc6040c16a86830a92) (ReplayFast.packedGroup 6 0x40c263855186824cf41fdc97f0a0d0dd62e9866126e20dd420c841311460fec8a28689258615447c9807f1b8a065c3dd43fb8ba619849b884d31a2a17547ca4375876e06ac2e9866126e20fec27183f5015e214c23f8375114615446a9925f03c2211a0f1c3230392003c0f185cd082e06ac2718bd1262600d4057839f078212240a181ab03321e5a304c62f0cdd0f0620b81ab09c625244078de71ad5078e0f183c11879153e16b86848783078c5bf831f177a12941828c9d0dee1f120f1c1e316f2305418f8655060a09fc50f41e383c62d5c2528a2f061a462c3e686fd281a1eb21c1c7c51ef2400a0f1c1e3070508a63178b7a83930c8c0e48229001d0efe9db8a68851f0a5c5f94229863e08a2136c297187d08a6136828f15da30345ce8be104fe08a439883bf214908a61d8869104422a0c2d5832504524d8412b8a5e851f09b45be854f051e10e42bb83c106020a5c53f4577852e2ba22a7c54f17ea2b4c5e283b104fe50b411090a50e621bf42bb8c4d103e45ec534454f8c12153c17e8301145a285c5138ce51436241a2a7cabd17de403c3ed87d71f1a4dec9e5854e8c132eac559900f19ca1f5c4838f8d14364c8c17e8b0e84db0c7c1368b7f0c122d5c2528b7b153618bc481460996ae2dc43468b6707622a6c4558ce5201e2ddc3ed85c90cc21424517822916e909b618f826c8a374a5c382916e8703192c9cb426d84da2b041368c1b060a2f8c5d785a7094a0ec441f857117ca1dfa136c51b04da2b3c55b85c309620c1455585a724662b2a136c51b03562adc567830515561294391838109622b1c13f836b20a23c8c3eb832d22ae18241364723894a172433093710a12283c3918ac48a37146c509885f177a2896620862f107d284e5098bf091d723c414b88ea8d7f01fc67f88a88a370c14512851b146608843468c37177a197499181df0b4e1afa28dcbf1060a171432a822117d2077c7fb873120ba41643ef851b22ed28962e4866126e214245128a33177a30bc31a883e94670c141e0d00f07821f5a512cb9f149e2f9c252872294270c143db85a7173d20fe18284a5107d072619181c9183607245098b87285a2e1c5fa85c327d629a2509c1c916e2305418284470f8a32742528bae87070c142cd87b7063e2b020e4c3830392310a1dfc3011505072600781c9070630f41df8b7e8c6318bc62043bf877e2fc229ecf231e42110c73143bf986e06ac1c0830506d606ac75e853d077e1e2435e8c9d093a05840bb84e11d1e4b646d6453d83be0c7c567438383920e0c29e800f180a18c463b453d87060724007853d16f9241e80787d71f1a4fb453b453d920e12c429e8a13060229da509c907201e1f5c7c69323063e2b82483c907060228b2483c90727d629421c1c00f03920e0c5bb8b670c6312c429ec36b03560e047ab43838392078c5f58c3119ca4c0a1c0c63107063dc41c08cd518ea138a0f1c655063e28220e4c1c91836078c5c38c53063e14f456945d58aa2354a29ecbc504fe4c9c53441e3982a2dc40f18439852e305a0f1cb710cae078a0e4c1c9001d0a3e5b78c0883c70c1422387c504fe15cc34d849d0cc2400c50487d70baa3e3421c912303c6053464a849683930a3c621828f16fe0a3c5098305063e072461e8c410a7a2b3a0e4c2d50dfe2b3c0e48c2e94270a3c18f8b2f187a0e3604e8ace851f0c7c1478b7d071a284a50dc10309da198416a91450dfe1a0c2a8824d14360be442b4a1b97de403c3eb8f8d27da153e9918a16871b2af432a90010fae3e3414b81ab071a30b46048ae909624c8c0af8ec8871b4fb408184ed0cc245142a78481049a285c9918fb505f205341c6808894272af432a81ab20021f5c7c68a1314360bf40af8b1d09623b2250dc27f0caa469c5664a1384fe3ed460e82e4851f0c7c5098a99051e0c7c5098b790caa0c7c5098a9920021f5c35e81ab0b362d9c2588a1b16f648cca428c68943713b433082d5228a1bfc1268b751c9643140bf9108851f195480087d70d7a0a3c5bc4a138caa09fc1828a1f14130c142cd90030f6e1f5c35e91fa93f34034540428f851e2bca3d2c2fd0f49270e0378c3a93270c14579497f85fa2cb24a8c63516e924de186830b060a286a484c30b060a2bc22f0d3310bc1003e191800e90e3174c99c47418c461a12329c6371205003e18d800e8b7b3cbc73684431e6d003e5c68b731846309400787410ca616f45a1831f12111d06182800f1686451443845bd8e820c14979940921f209f42de8b3892130c148a2890915ae16f49f58a1292130c1497987b68c8b14e4322453d8c5e4e7429e48a7979e3082438c74128d1211e6988f92907f15c480e400f801e118a41bc17b106d20f671c8eb102b63a32329c6550ca631123d2ca090f4920c64618ea68f5f04940d047859b4e338c7994779a2ee3e3c7e9400f8646003a38cccf5196e05bc64b462d9d7638fc0b78daa85130a2474c45258c4a187c292460f9b5e39040b78ebe8ab74e5c7c7884683ab28ec753413b8f5e2894799400f938604ec0ea8333065e09d4995855b0c1e1c0438c81432312041c007878b0e06009441e460fa2f220c481a455b802a49c413a901f065e31920eac13b13862aec0ea8485027a050c2ad80150ef1156e8bc819c83ab270c09d8abb26563f04451834105f20c6c18f80150ab6)) (q (ReplayFast.packedGroup 6 0x462a1dfc535163e2bfc2d3831b15e2242443a42939f6245ac0ba8dda83170274149818b077e14d45fa8c5918aa32c43ec876b18aa18cc60c8832877f0274149818b06360efc29a87e30f8a3de4285828f851e2da21dfc5350fc62fdc3e687530871062e1df818b05260c6c136c26d16f911ae250877a87cb0ec420186910b8e08849d98deb0e9a1dcc7d8815d09990efe0c58c4285d3100c3a79018831714d40c58655095a453c3f1418b8a6a0a4c3f187cb0ed618dc0c58c408527027429a84b506360a4c17483e5119a2fd45c383bf0d690f9e4af90a487cb0ba4149831b013a14d43f187c51ef2142c185863728d22da2174c09d0a6a0c6c14982e9095a19545be87a5063e2b32061d4550fba1b043ed87710eb61d4c2e184ad09421374902893b07ca0f9c81b8f8520320e4c0218201018611ac36e42e986161f8c3e28f79201e18dca348b668527306c621831b0a6a156c1498509186e0ba45de45098cc217249b8850905810a4e29a831b16fe0c7c2518c3d159e166c149455b813a2fc227dc7cd0ea6406221cd3e7178d0616297818485d30ba42b1409d86460272148c6331065027604e829109f60c6c21c8b7089f729ac0098535096a118c60184fb178d0a4604e85350522156a267c5af08d250ac820852f08021cdc0c24291895a12d418d84630522133c18382fd19a63d9a148c4b508c612b414884cf926a3d9a148c4b508c612b414884a1213e2ee2148c4b508c612b484f831b095a0a4433b931d1b710a462568c39052251549b287d70fba10049768f8d0d82133c6dc8b7b14ba0574889455b813a14d425a84630ab513ee04f84fa8ab7300400984fb177a027c53044fb89f64c846d944fb876e126c30d862126d236cc7498e452302056c76144e78aee2a92148c65516f60a4456542e789422ef20c5c4691065027629a809d05ce0054273818b098f16cc26344e7802a12b41db84fb096a487c0a7901f09ce062a28bc41512fe2bea273cdb902ea05ec76492491c95105618382fd061628e2173c09d002a14d425a921f029a054c990831f082a0b9c2db88e10a2e288c59984e715e90b9e5328ad118a60b9c5c1451791c2145c53484c7178a1dd4569451789460c2c31b856d0f9a1bf428b827d0f6e183410f8a108a2f28c45ac940d1539105620a8517223e2d34251855a8a2f2384a2a87db0dfa145c5138b0f15262bec180940c8a2f51543eb86bd094608e48fa8c70882b12b432a84150a2e51549cf83170af225fc4158da5142e027c559457996c628e4a078aa48ab7195411c8af90ab62a4228bcb9515ca09f43bc4415895a1954251830b0c6e44bc3e087c51ef23edc35785790b8a4444551438d8a2e0c341858a28813b14d400a831b14f202740c5c01506360c5c33b85cd002a0edc25a921f071a105490a88630316387a1c6c4b5076e1d9400a921f095250bc6e287571219027618f831b002a027429a84b5243e4c8418b8763095250bc6e2838d00ee01f42ac861b0c4224340cc8db50d011df622084491ccd1d96022804b15b51d8e29a84b518be12a46e2942f0eae2ffc7e089cc8eaf186c0d3807110f50276460895d12ae227c04e8872871b12d4660875716fe310c1c68b2e8eaf32043e38b9719022d3c1498ae68e67028c05292ed267a4e9c011802100ee01d430085c9264a159a391c07701411c1680f92d91272138a10acbd10ba6085237bcdc5121908568c0917925da4c8410a84e28cef17345e845e58cba33322eac62f280516ce185830d14450ba63ab86bd05d115b6174913514810d461a8927e8aa34b4c344454f8142072229ac31b0001145e5a983071505131e599830714d10fee6e2901f03910f36547924110190f0610f82211429078e0f1800e86eb14ec2b64369910a403a000c00f03c600021b3c4050799078e25381ab27e61d8c6e29321151d00060f18b7d06460002151ceb11b4e05747464001863e00020e4d427106e141a0ddc1030a9d02be5a5879680af36dc799817b1c91000600081e304da310a000c00f0356078c00781c9015e105c200866b06ea000415184df093a015c34492c30a5e3e4c0dd82c3a5a60d020ddc14d05f20b0c5768ad310da2acc5728ae110fe238c891859d0e62417482c87710fbe1e6c2f286af06d211240dd8a170dbe1cca161c2f9029a08843be87310dfa416438485d518ed015e163805705aa21bc4a6889905fa1b1a151c4d309024d9c7ca91af25b22434151832d1aa50a8e2699367090246bc96c890d02a24c542098419123e1c4c18b421587ee1d940ce40af801e06ac0e483b7001e25240f18375101e138c4b280af00ea0b6c1e082a30a5e19d46868215049a0d0417c831703961fc413c86291a4e211c0a6819906a61f941b385b30a2e196c4718c7e854701d41e082db101e354c7c991af203e0a8c08186830c46221c4e142a3a35e0c5c1fd40af801e0724271847f12ca0edc4a481e306ea214c057931f09f64b8c94f90610046009c21b924b0aa2131c29786750cf215948c8853523a20a8c05182c28a2f0b9439886fd20b2145c63b8ae10bab2f5ca068a768587141c18082c31505154616a86770cfa14d2263c00f0392078c271894910a60dd498f9061004e492c01184c70d06188c2ea8f9d0aa1175619780a3247d131e00781c903c60dd4271894910a64c7c83080272496) (ReplayFast.packedGroup 6 0x67414791890cd2117436888d70ad9150671481739d4e05cc78445279d82387475e8dcf1cae08ac4f744cb9cfe2f346e742918cd21b42122ca4b097e0a4412041eb84e6171a048c5b903d60244197903c812307ac2dc8091032e063404e85af215e129c21f93a309c240ec55d847928ee4d6c20f86bf1f7107ae04e8091032e16e46e2831f031a149c0f5832f1196092412284910a8107ae38685af0682132c2ad81bd037e07ac9d1903b1f2e51dc928910483d716bc34f8491229616540f585cd00fa184e03a84228a4f02446e2818d0a4e09d419792dd0391149e04e80910636065c2dc8dc5002a16bc0c6832306822d0c309804b0c66053c0a885272512250c5258a8f048202dc25f869f09220a44933846b10ba0a6a148cef1057e0a42319d01f25b2499c1214613813a0c8c18d85b9002a2d0c048818d032e16bc0cc845d28ee2aec24686a309222b6c92c80b68b730c6c2dc841501224b74197818d0c26141a1f2c8f507c9184e6e280908b73024418d818d162502de525848709822b0a048c09d012209bc13a80b701220cdc2dc45c7808e364c69c45b981224cf419787011f8a0672048c09d012206ac0d385628b673c0c6ec8f010db23a0a2adc55b03c916ae2c3909c8af3173497185fe8ac73e047c18bdb27a24412048c09d012203d2265c5ff0c0217249e340939bfa056c72740918122462404e84cb0ac5024618f8341013a15ac2d780150d3e15e486d84e30e66107c0488fc50f2d02460ce845d07d61b4404980908af315ac18d809d0af23f149ed87968af3067422e86fb0af1024604885408af300542bbc3230adb090c5a1456b86820c6c18b456397b63e022adc8a903d9132e26587968a470e2c1c88f3e8a3b290c0b281691acd145e37288488a13043408580731a75139e2738aec89f7037c99f44dd8cc60a3a267c43108ba117c33487b8899b3e042938d4889972a3481442ff9f8a1c020eec2ff14e20772263cfc51b8a0672262c02b1a161a5224fc9490c760fda1f6c3ed0b29123e30b861b08bd120e6cf848302d6059c6ab44839ae205f4701446b88a242a2001c03f0dde1bc437080030d9508f606c823c880744a438543e788060f9c7ad83931e8110a66898521110505762148d6102ba381a214c16f02b635d2201c3950805105628b841513250b9e0f686690a460b9a11ec3ef0479100e1c783971e910f9e1c883991e890f9623e847b00fd0efe033806505bd0d9e28e85da85d315ac26242e789da025407f848f157e124442642919d5238b40b78d9c851f04340859189022509f658c8b1b15e22a2483d8b16847b0e7421441e395562b242028ab683173cb42228e6a8187291471c409d8a6a0c8c061818b002a078c04e831b170902760c580150186078c62b818b002a030c59882fd013a2fcc2e193eb14cd078e18d80c3013a062c00a81e3051e2fda0f1c0c303160a4400a81e3166a24d43bd8b0283c7030c0f184af1835078e061818b03c600542d7829105ce32c43ed87dd0ea61b0411e84010996240480c91c6847b410411e827d08060bf45ac42e785222f1c60182e914d509f62e1823d08062d64556827d07cd08f665887db0b8612d42318f5d1a6a24048e393cb14c5078e19181e3047a030c0c58015013a2fcc61c840718ae12bc25a9224847b0c8c061809d17c6030c11e80c30316027433584b508c610841488f5d180645b448085c319620ec43ed877106ce4c44608429189422eba11ec4071785030e11e818b002a2cac19180c2847b062c0f183bf08d2005425584b528b1030e0c5801503c60b9c1df823d1872310400a80c3177108f60c5801503c612d423182e7077e02741488469096a10841f28f5c818712ac32a90430fb61dc43ad868f080e16e425083b101860d9c11e861318550f962038bca8523078c23483bf19621f643b5829085cf0c6c0c5801503c60efc25a809d07ca0b9c263801505821a3c2e1846b16f62ee452e8c2b043e40643aa849e88d712ac234846b09062d5a263c5c90b5e150c909864129260e8c7d144838c66193c267848285cf12841738bb9087b0a5c5ab43e5831600540f183bf07ca30cc61b8bb508d211aa1f2c18b0b5e00540f183bf0956196421e83e51802298c48087a50eb24f9464443e5802a0f945bd8b7f08d62d5a1f2c659095616bc00a83e518822ee43d2875927ca2b2a1f2c659095613a431983e50956133a1f2c27d05fa120c3bd8a61159e16ac1f24483977a1e94555443d893a1284875890117720d5c5d944398956101c21e43bf86460c6c0c5809d077e005458f8b1b052e2bc21dfc09d173e02740c581e3002a12841df801517e22d9c5f68655095a1e9431984cf156d0efe25a842117d612d423184091a223d720f1c1e303150a4e29c940320122e4a0c5c323031602741498b15166a170c29a84af1666128c2638a230cae120a149c18b165a027429a84a303160efc21c84cd201e1f6c3eb87dd0ea61af43608293161a18bc8a38a1c899b12ac5888b510c5e510a21cc4a3163e2bfc58d84ad0b4e31a21dfc53509460efc21c900f0fb61f5c3ee87530d7a1b048848293160e13342d6878b0aa643cc35b8869150e339458444cd8a6a0efc21c900f0fb61d4c3eb86bd0fba1b0414984a306362c2c577830504710a4e25185a7052510e658883bf0a6a128c514838d09f6))) (q (q (ReplayFast.packedGroup 6 0x129c2c78625062e13bc24d46d18da21d3437b86d109aa4df23a6d27119751cce282873327811cde282858909d6160c27685ff0ac11cce28284eb09da2f54399470b8e160ada368c4a709c61b443b38cba8da31d342c484e30c3e1ae4009849d0a0a13ac27687370da234248cc833f19662c9c5928b2d19d62caa368c5890a0a13ac2c184ed0bfe1cac2b086d08e9b138c9548cba8e6f0cec19e872a8e67141427584ed1ba51cae282858909d6160c27685ff0ac23312181c303122908c665784eb1a4a351c64d82311a090a566928cb9052a3412368c70b0da11c6615c831687a711dc1e9470d90de01b44a642a7854e1b46657835509d61b4201ec03d15be2d1a153c61f0c4a13ac30c820f054e2312385ccaf06aa160c278820f229119ee33d8b4519e100f6021803d1945106e20d8d448df7084415a46ab81be436444b45058b1e189428284928d0312b425788de8a0b263430f86250c4e186428286fb0d0119ee09a813319cd14162c786250926005437b868109aa1c6430f85890d72004c23b84d312ca160c490867b096a14d439d84ef0a0a17e44e486c5197d141623f84810cfe1aac67f85048d57162431384eb0b0613b48e985650fe20c5a277c58f09e213bc0ab8d1a8d031a0430c861f066a1a12340c4e30c3e13ac2c184ed0c321a0434286ab1996085c86e90af083e4b0468387f306e2186430f868511f2228a37dd2710d911bde9908cba8ddf01a4031842a8d6f006435b469f8d3e272a36ec301061a26ba0a0c14105a2253a368c3f9292a295a35ac5890b061ad42fd46cd80d2019c32146c599f232e40ad816f19be4b7464d46b780ca041a35ad4a10bfd1abe2e585b28a3f147c2b045f3a2fa2db2149c62f052517b62f685f28d3f268414b89ce8d2b09d42c6858719fe25e42fc83a3276106e60dc893d044d1a466968780860f0c1c4cd468f8a1215ea33ec6510cae281a33dcc91191633a40bd8cac82ff05fc37b465986160c344b0464f8afa1e1231dca3513a518ce1ce86cc898f233c33d427d907a131c13e8e1c8bbf01ec03e82de8b8f3e7c35145b9a552015a2d9c60123aa17fa2b6d26718f9156e185891a89bb2f745f044038bfe18041e6c5c90acd0f262318910877f038428a42a3866e0cbc380429185220a8a17fc96312ee0a5c4b9428b83ae156a0eec297133d034e61c8a03052e26aa026c04d066a034a09dcde508bd0276069804d01b602741df901f0999034e069828b079a034c0268509264215b2069c0d3094e034c145804d002a100a069c09d05fe1374145847707a604ec17f804d013a1374145847707a611ec33e8663029223d4069883905cd034e14582ff013a11dc26e83d305ce027414582ff08ee0f4c18f804d0cfa11ec33f84310cc60c6c06984dd0792053c0a888f519ee47c4936835d0a1e09e4451849d0646053406f8601082a3ac479481dd09823cda2bbc8010f461ff217fc2ff009a223c14742ff809a0bfc447857709c24b642b645778516013417f84d30aee508480f4577809a0a2c57b888f235a0c6c19686010e6a447c41e42ff809a100c145c04d05163f7c2bb828f865a0b9a145c09d0aee0a3c3cb831f05150a3e2bb809d05fe198c14742ff8aee1e5c2bb82ff013a0c8c0268fc521ae050422e831b003e0b7c199831f042e219439286010486229a17fc04d033a0cb417f4577a7b60272127c24f1eb915b6196891883ef07dc41d426b8b9e09ac8e9456b95fa3ada147c09d051e1e5a21fcfc51b8a4624086807b099d0a4614894191cfd0a460af86c483030a4496e843e82ff511c02bc0570ada06040bf8d68842b15ac10a816d02fe383a2b6cda702fa38e22b5ce8d1c72059c799443f8e563aaa148c89d1d55024696c82e6809b013404881ab052210fc6e292dd094e2a3a2add3c1290e23da21fc09d087e149e99e8796898f262c0b28e7e887f3f147d2828a8523024402682911b8a0cbc0d58421a5ba0b9e1f085068523013419780910356027418d831f0516105441e428b9f8a04342639189051e4844148845c8123024419b804c81230134048828b05ce0fb61f0832f0a0d0f865aa8d8b02f63872173c09d0122013414592dd05cd0ebe7588f3709823ca2173c3230f2e15ec4c6917925da0c6c5a185b9037d0a2e7e2810d1b8a3e949ff427d82be383a122cc3917f241d2026c245009a068c0d5809d031a0644198827d091e51dc1cf835a84fb2ea4352424f8bbe3da2122c04d031a06ac9ea809c842b392474b81651e6507962d98f0482bb057464f41d5875e2a9a0dfd2ed048501362ad856b009a2a3c25381e50ad60d042ad804d151e1a8434f87970332065c00a831f0636024404e832305de30e45e78ff903aa2104547879708760f8405b8cf90a4e0b9c0df846a83cb15ac21f855b009a1e5c0cb809d08ba15ac1a08a8f0d42250c00a831b01220c8c0f28ccf042a09145a14215849e12441f6842083cb15ac00a831b0aed01362ad83410ad6005418f831b01220274191856d0b8e4bb48bc82f909c21a7c35080a52642028c10a8075033a008c010801f0516113c02692ef264a07440f2862b04564584972948704f9171e8bc82ef18722f3c31992ed0b7310ec0ce82890f1a045c08a804d09824e54265456d8ada4bb4271456d802a0c8c976856c8ab715ac00a831f06360c8c6e28fc5013a) (ReplayFast.packedGroup 6 0x2e6a147cb41186d048604684e300a64de48a1839d169601340909429053241b43cb412189c6048404641418bb2141418c86c527fe46ba090d143009a014c1ce9379086210649108f931146411c836408d867212d429a849d0242023416489d8811b138c0a089d92852043424e83830d120a3c3cb80df014202342a2428fa5b20a3a1c1c59b080214bc1d5916305321e7c1f086c88283100416a86890a5e27647fa85e68243127425a8535067204840a042c3a5da1e5a0a0c14113b2276c31783830b05052e339844313a10486271841908260ce424e88a325860edc7c984130832228c344852f096a14d4200812113b2052c161859b22c6156c3cf86c98d7a346219cc4b50a6a277a0a5c4130832228c16193510d1204dc89f926308320ce40a587f10e590ce607883391f7e0caa161c689058637140a580970d8b0bb41a04013802647622f6c0130bd913ee00984fa88d7004c23542a580260a9235cc01327791ad6009915284a3004c12844278026109a352c0130e05022e009808a8cf7004c5ae466d80262d7a32cc01311790936009824c8cab004c8f846438026512a315c0131fc902560098094848f004c123462780262a2a07fc01301fd0ab600982ac87e3004c1f8429f80260a7a150c013054118960098fe68c3f004c91d461d802647a230cc0132321165600985948bfb004c31541bb8cc606ea161c689061e0c6416145f98b52169c52645e385a20b4c69145d985a20b4c39645918d32327489641cf8206073c653458f8b3616dc82187db0fae1dc435e85e30f0632722c4c88300dd160ea018f7d137914ce182830d146d149e1858997133226741ddc62f22150c1e1dd830712e90eee02686588047008c01483bb19e501ee085810d004e01ea292c3b70bb101ee03d835c8a0b0c3c59d44ed861a13b2278c221043a258a277c4ef09622702277c9c10a362772276c30512c513ae5038a05133225cc4f489cb27ba44d222dcb99060229fa219c30d29490c964b48981064a268a20dd49118fd0efe32683be87f312d429a43eb97f22de21dfc5b527890dc67c08f83099e0ef403b83ea86ab276c317838328050ce604791e685930ce418c89db0c5e500c3e282c91ef2523a19ec29713450ce60f889d105931f147bc900f138107c664e81f128050a9e02689d8852b1b3ca0187c51ef20504801428b8a4e1cd2118c079235d07c6182822883d712c480689b683af2f7c4fc8c0a82c725ac25889668283192c32a89e8826f18743a0413380264e0a082c9d519da277204ec141111d02660d581ea80b304cc65e40418356373201ec8cb1231004e2c786250926141430f8625002601a401e804109aa431c8e2403d802600f402c4041802631ac28286cd0096012402384ed0081016628286cd00960124023861f0c4a13ac27690c713f60dc44978929125624b42998d3d1be100f628280130d9a012c02480470c3e189427690c7007a134c020c37114f900f600986250c3e431c03280690a0a1224271401380b2010401e8619013204dc009809d008200f4282816325da07c408241638b12160c1aa413780b20cf402c83390026027401e8505020b19b41fc8c208027027402c8041007a14142c4858f0c32332ca4f83a107ea004c48280998a4a0efa009c61f0c4a116c2c486b90026003c20d40598082016409f8098813b010401e85050c3e18942318cb5073e2d2c23240998e66010202cc059008200f428285890b0617ec14a8cf9177e35146a38d3f097e2d2202cc4eb00b214140eb40598c32016418785250a0a162427684eb0ac2160c2ff89b10c3e1ae42c880410b1e189424d8a9518dd016628284ed09d6158402085890c3e160c2ff940b00f218943138619020a1b22020c0590b0618643528041067a0b2202cc03d0951010602089330082016409b85890b0617ec11840598b060164275850509da1584164803d0b1217fca0580992235016602092ed00b2160c2c485fd0a0a13ac2768cbf1872351c6928c6d060a41d202cd2ed0e6d0106164803d0a0a1624275858309e2010402c809d0bf60a9c8ac828a813b00f416485050c321cdca0585252235016628285830676036c976872b18fa456404e4041859200f427780590a0a32bc019861f0b12189431385830c321ae42fd82a7002635144568cb91a8e326c68f8393167e2d240648163025a12bc2568cdf123a343c02086cb1eea1b5437380810f4632a42198cd080b30b2401e850509d613b42b087370d6a502c108911b06360162277c03d0c320cec06d92ed0e56149463e42c985924df21fccd4519f212fc69f43558bf20a52164c2c90c3e1894313861925ba1b22164c03d05924bb49be42c98b12160c2ff82958a0a2f4c6a28d37098233e2118cd470a0a32bc1aa862709d613b41fc82bb052a2cf20ebc4ed0ac21ad41a041378c4e13ac278870b03ad01663138718807b12d436884d709a613bc66580e50c86016420e940119fe466433d866d026e00f20f8d0730461016636886f70c8500f66658505195e00cc2768059199e2b8c164803d06e207c462787692325190e27786d109ae1b12277c5050da213bc37b85830b1217ec20e864300f21cce2c78625235e126a37bc4d30b12163c3128b4b199e126c5718a95235e0ffca1444ef8da2135c28285890c4e160c399841d0bf61ad432187f10682)) (q (ReplayFast.packedGroup 6 0x277c87f81eb04ae0c920f5cabb0d5d077619089de815b048418d801308ee02b401c8121063207744ef849d136a2644329898083bb0b540a092710a0902b605684f50243004c23b83f903d6004c09090ff093a277c87f848108fe0cac134902d0fae1af40ee8c9c83d702b44ec4121802611dc1fc80ad002611dc090816380722762090c0130242120423f826906550486009847707f202b4009805925f211dc090863d03ba058c190844b0072160428881c516f20f0413f82e30e621bf452d8f8b176d058e00981dd08ee016483084d3065614940b141dd85f2022449b41638656048431e80ad00261a4c02c92f908ee134c0b18317068219fc411850f0b02161c7e8825522f2077479b4163824202b47fa801300b24be423b84d3093a0b540b188231aa6161424d814d264207744df8b7907ae448a0eec6f503b9058e056801308ee14bc0b182d5093a07ac30289d90b1e277a0f5c9d91742277a0b1cff5093a058c34d41dd939230f20b1c49d0f9a1d4c4ec89c113be07ac0b14121815a004c23f847709a61a4c24e8121064200e40ee82f90112447a0eec1dd13560f0413f87d483bb18d46144121893a048449b81dd0cba195c4f6412180b2418404482d505f20cac292810302421a0c32481dd844e27648fb89de82433fd42b286750422093415c82791a4e0534090863512a230bc608836917cd048634e87c51f6e0b945bb907517822dfa080c1fd1db102b605685490026134c23f84810c0502b600992f5090211fc23b84d3093a33fc3018bdb28c619e433f867506820be4056831b06320c3c1758619020210b4a448ba5190a1a743e5868d02422cbc61785e51835048609089c0815b004c240847f19fe134c301867f068219d433d855f08ee4bd4a31852f03ba207417c8de707f22e942d5849d065601642e78255015a347415c81c503da089e31a89d483db1a743e6909109f227520eec693062d075e0ef8ef080570ee4a3a802a837716b41f98543215e155468b418b886a0e7495f90772725057629789c713c6233a0a5c5510681004e2538012813b3f344a591748123024413e401380260c8c04e409382ba024c5d840df8a7a1df40c5409d813a004c19080df063a26044ee89db0c5e27044da883f1345037e00989dd063a4504190849d0afd024e22184410126350204ec4e30026104c20c9341214643fc190831d0e8601641bf87b48027138c04684b50a6a02740268aa901be004c18d826d1885037e02681030cc637443e482ad0d0a1aac14e409d811a013425a85350026138c2008413082e10640dd843115523e4c90d814d09ba0c7c62184e7013a51f420d859d0a72458c057c9e10f3902767da8b9881334b648d782e6811b004c4ee4059a6a2008a009c4e3011a107c20e8417015e02742ee84b5093a01348a685e306360c7c97680df1552026424881510296075c7e480290c5e07b4113861f00260d04440869121a63a740cb82f900b2068434c86f30f8a1c3c7bc838104c902661b880231f022d2c04c8115077a1c4c88241d7893a01348a6831b063e040c0a6849102a2052c01482270026065c22e92892762075c31a8c2a83af075c5b088fd1491075e2d3824481bf037c3178bbd17e22b3c41f8b7e82972aa420b841d1a620df422e8b4b0396364a06fcbdf18162bac5128b9a815f0274271808d083a10c406f81d709c6023404e80af082e12740a6814b0452077431784010b4e430c3e687530d3e402c17f42299772105c20085a717da170c1d885330586181c30582290b322972161c5a70a661a743e68753201625ca122c7ab16f5052e2718491083e052c17683fa83af138c046809d086210740eb80df81be133a0ebc4e3011a02740578631082e100424e849103ae2ef45f885a708661a743e68753201625da0ebc417080217e45f8814b071a1a743e6875314c2402c5de414b8bc6075a057c417083a107c45192b710d6014c344837d0bee1b149a8409d87f2277c05784e3011a105c20e841f048a02742f182c30d9e48ac1638657093a4b644a1816309d6451c3e5873f0ed6052a122c9df015e138c0468417083a12d424e824506aa0b244ed8d3305f213bc4e8435593a212c434f42c98922075a122c24500460dec1ae89db1da63d9c78b8ec91eae3d3429185f7008600cc36f8f0a848b4b644ed8ed3128617dc2f885eb01e21b1435c41d78d8a17bc2fa8d0282830c3c69940df9696037a090c9d113ae33944c040af896a14d404684e3082e107420f849d11461a242a98c7305f2277c4e081050f8a3de480789d0811b0234271849d03ae10c40908141015e10fc06f92d9009a50a483682a707061174247845f155e0e74334842506fa233c03a802903a238ba057d429093a02bc96c91af048a0f84164859083e307c406940af820610c4693849b229616142c583e909f602bc22e41f18cfa0d520a0c1d70242023421884e3093a3e4c96c8141087e0f841f581f118710fae32b86cf23ed07c614b9074828310c47c9814103e20ce61f58c3883e307c4164cc990f890a7614782e6853303dc83690e3208d0a3e33181030d0a0a7432a41d7987a02342718401093a048431894030f9a1d4c14c89df009a2aa45de828f03ad037e3cb849b01be496a14cc49d024218c4a0187c51f6e023421884e3080248847c9814d13be0c6c5de828f2262) (ReplayFast.packedGroup 6 0x4c84741400b80024d440b1927e801312d40058f0500123a0c076816d09aa3c2c7838443072a371a0b6c00902d905f69448f00801300243b38e2880130d2c3b38e2900123c040058f0509aa3c2c783839502fa376437c869725123c0a0bec95925624a2429240ab8a2e1d7a004c7671c52048c0058f0505f612d41bd800922f23664065817d1e12135478581d71e0d00260058f0506f60bec1c784b51bb21be4206875f0eba1cf43698359001202aa1bdc3d9256237641aac3df1e150d2e1a58f0885f70f1c1aa400b896a136426b8f0b1e0e3c24094844305f63c041c889fd1d06371c005845907960d569548d9886974aa40be8d9885f74b2c78584d91e0e12d4781838b100638a43b384d70696125a0bbc1771d4d05e61c98f0c82ef3c240cf854102f205840bb8eff1d06366407882fb0f0d0d3e5a58e5a85f7067c78481611d0605e477f804d020605dc6cc91791bb20bb478584bb00023fcc7cb858525b21a8c78284e107be29ba158d13d22f228ea138d1791bb105b67848e8302da09261988efe83af110c67d418b842e33ba0a5cdb91b1612fc6d941218b7614e42f0919a820b174c81285952042291a079c1af035a01fa06bc5f709c902e623b866301e6374430d8c5d0d1202e4300841d083e228a05cc0d708ee03cc34482130cc6374430d8c5d05ba004c69180b881af11dc06b40f388ee15242ae810501e6014c9bc87b9029603dc090414b88ee052c2ae855f0a92335c26f8d210d15052e20b84da8243445400940f3820a15742af854908ee03cca2884e30f92348a082c47708c1035e192885081731a2419f84e4816f0eb4a1d807e807b0c8c19080b7020a260401e88b708c602e4969812121fe3f3a05cc323020a00f44e980b708c622dc190831d13020ccc19783371c3e1c7406b82270172048206bc8fb0596264205cc32306aa095c190831d130202dc4e8865d044214bc0a589d701ae02e41a7414b8b82077c7ff40d78646041401e80b706420cdc9ff85a301ae0f5a090d35303ae275a06bc32118f600f61918321020a02dc1b8832f066e048446c893904ee0dd44ee80d7007a050ca0d403d86e20c8408280b7024224e446c8277066e0c8c197837513ba035c01e412186e20cdc1c14105816e0dc4199832f06460c8418e8337020a048400983e082430054240803908fe33fc0908a00820b02dc1aa837106660cbc1918321063a0cdc0a582c51f820414510414b802a197c0a586850d12450431e852f05f6387c3f44105802a09fc13a82731b7e0dec17d827120ba1f444578104816f483c1bf83210b464ffc8518355065e0c8c19b82b1016e00544b489d3091a0c0470f40b7a1460c842d182b127fe0d54199832f06460c7419b825721fe40e4124818b075e0bec0818643016e301c4fa43af875e0faa0c5c9d3091a062a1ebd0ff09160f5c12189f3130a25b43e189f087d7261403689f08173175c05c87e48243197c090844b0b160e0c27084930902186c412418ba146199c2e885cb0316090a1ebcc39184200e412140b986460c84539934101710dfe87f837106460c7433390a306fe4ea21e0c61d21050dfe2188337070611d461a80591825062e590818a86eb172c1ba437b9b7e197c1bf4375a862412a1aac37106660cbc1918321063a0cdc1ba801506f60d541e083d702420f841c689aa87c3052c27243d78b463e2415889ab134e0bec794840713410f061ba801506460c744d7438d88ee00e21aac3750666197c081868306f60c849ff852f06460cbc18e8337071a1c7c37f8b7706aa1c2454d43558f1e1b0c54d81df06a90e3632f862486ab17041aa437f8206450442b86830286379a1bdd2f506e90d3e33285cb26a614b41a7854b06f614dc2f64375863a0dfc1ba832f06460c8418e8513049225ec0ef84ed1dd90e0e00984de844f081c113438184860b921bac31d06ea0dfe87f8b7686eb0c8c190831d12f60c8c18e89ad0b82077c199832f06460c7419b89af1f9a26a4986878f0d860d56278835486e30c8c18e87f906660cbc1918321066e0dc493b8375060a242c433822103be17041aa87071ffa206c40c8fcd261a20421bac015060a206a1b8c3230642095c3f7927700da20521b4c5f30f450d568598340864b011c62442e593a60b9418d8b7285d70c449dd42e585c20b9460f82eb184a2d0c2db80151846134452a42ff80724502172c2e5184a0bae19189d285cb1ab41708b4305d60bfc1728b230206198c34186850abe154c1e9824d10ad0bfe17282d516450bae00789d285cb0a3402689d2859316d432242c38862210c7c042ad8c5e192c8fb429d8cae4e6a14ac573088e1842134cd2319fe17fa122c53308b508a61828301109d089e8d98792838f071c1ba41fd8206198c16a913f0d0611f46f341f1a0720caa0f6c0c507ba22320f5c47508f233fa0eec62f21c907262d5825482c71f941fb85d320c1050624e80ad0026035c0b18939063a277c170814124e21c140e4830f052a41d20a0c67d02821b3c29391f7054d058e06b8013015a12740b186ad03e1058e0b189de81af035c18e89df01ae07744da83190c5e127486194830f89077605689da81af004c26980ad093a035c35686570656119c137904113b618042cb862f0a5e439206bc8d909a61a4c0ee81ed177a43fc0f5825701ad07b626981dd11b2)))) (q (q (q (ReplayFast.packedGroup 6 0x1fe4190862f0fde20fc3fd4067814212d49078109207e188497a85cb24ee006400b806700d20c741b881590b66135c24a4109864e0002050c06500c6028419181b081434c2419292f524ee012c0228047014206740b382e5102a20642348c930f6a1ffa050c019002e0c74191815881270194025804700d223d4246845c8093018c00b80490126005418882eb2882412c05086170c36129c033806505be013400c810900c6012c03481b10fda0b9499587010682090c17a81278922187a049c0490636206a024c04b0092024c335801510d21f9c45f886f129a0884427822902e2206c146832302e6196c386895d27da05f438d825b04b21cc409382cf20b21c9c3df883b0f65024e049881b064606dc4ae4171809a206a049d4410092024c4108171105a212c413927705fa0b2c3638844812751040c3827f2882018c00b80a1030e087c180801b00ce074400c804d02b2019408485af0096011c03482a306560b8c93b85cb006e1cc42b386af21d63f343209385080212740f8833125f60f3c0498bae830f01343fc404980ca018c00c801700ce0c8413785cf063e02840ac8171009222fc27e8015288222e408482df10ee0b2c3cb848309ae06c20b8c855109e00540c340498642249c18f8049002a206a024c06500c60c7c0b881b1008a09bc02485cf04aa164c00c801702b2012c0db8fbf03120b94a2088190fea12bc3594171808a09bc02485cf04aa164c2c38019002e0c7c0ac8171036e129c2e3417184de011402485cf04aa161c857821b002a05c447641b7917e0a5c4ad4167808a011c0b341958096011c7b38e731ead06260228047033a1ffa0c3c82d052e212a0bec8bf0d8e25320bdc049008e39b477682bf1e1d05e60258047195505de15f8ef682e721bc0ef894c82e3012c434894d09d202e4469893112821f6c807416d8b9e07220b3c19d101503f607e8a8502b1058e59d81b88257040c68e85fc81970c149ce91f4814f09fc32b877881370f4c147402d87821154890400b861e0a04515400981de002408e400780163a9c124800b1d4e001c016809b1c5214545b28d9902d24c04741409b81363bfc053817b1b31029e0058ea701363bfc06d901f02c5026e00583311d4d002e0538e8301363c1c016800724e238a451d817125b245e477f8f0b1e0a37641ef84c1138a15e41fb89f305de0bb400540a781363c1c0cf8007029a20c44aa924b003e1c8c32c409b800e029c785402d813600b475380cb1185026e138809b1d06032e0168ea701964c8451d40cb9e1600b4753800724e23c1c053c4bf05c9026e016809b029a029c0ce409b969605344b7802d9e1600b40c98dd8805b026c783812b1cb6001c016843b08923c0c1cf8070805b029c0c6809b1e0e00b41d483a5073e0792016c02d07a206340958e5b1d0603b40258f0307c6032c3738187066a3bea065c6d7010242646cc92ed1e09026e0958e5b031a3a0c04d8f0506623bfc97681691b31026e22184bd046d01760db9290805b032c714809b1e0e00b4741818d032e3a9c72d8f0b12260172065c02d04623a0a04dc09b005a0634741409b80f201f4003848d005a3a0c75392711c52026c1e981711dfd026e753802d1d063c2c9388007001e130402ecf0525b228ea016c02d029a01d40528830805b032c6ec8005029a00b48c08d98805b05b40958e5b024e01d4003805d03de01f401680bf01363c1421183d92512020478086d502ce05e4365409b817e026c016816d0256396c093805d03de05cc35d86d306aa1c520b9c38f02f9032e06581931d4d032e8bc88b280bb01d402e80a51b3101760bb8e83005a05b478181731d4e04ac72d80ed030e1b9c3a2812700ea01f4003818900ba032c21183d91e1611241b68c4b06860d747804189808607bc03a807d000e20ec7ba8f0d07160e1c1c48f071e023c149c385570855061e0958e5b024e04442248f0a82e705dc461817700ea019c00392ed099a3c1400784c902e505de0cb8f0300ea407c0bb818d1d4d05de6cc8f0b018e00b472d816d03de11240cc8dd907c6020436a86e5190e061c78392711c5105ce1628f0682db3bec168804c82cf04ac72d807900fa038c1bc82bf1dc90596146804c82570cc4095416382ca3a0a095c03b1c52043c74181651dfd00ee07791e08013115422782a0800f00240bb8009000e396c095803b031203d201dc03b1e0e001c72d816323823a0a0b1c12b00124f5a095c0071cb600247848ca11d0604ac0b38e288257001c9298e5a807700ec714812b000e396c0d5913c8257002441440cf87560de201dc0091e12059c741803b000e043c72d403b82e600260038e5b096a002478384d509a62d2c7538f051c52033c095816312de05b46ec803b08a63c0c1c481ed211d05b60ca82b082c710ec0048f0709aa001c72d8b4b1c5200ee75380071cb604f40ad927d1d0500260038e5b008e119c0099181000e396c02384670026002401d810f81ee062488a4009869e001e25a810f00123a9c0bb80071e0a134c7858f070886004c0228017064a40a44058d99000205d42d28efe800f001c0b1800902ee1adc009400782da37640b180091d4e49c40a18f0b1d060f7c8d0843b08923c0c925824d073e001c013926282db45e40228163001205dc41892710025058e0048ea7147638a40048ea702b6) (ReplayFast.packedGroup 6 0x2912045c08b035644f488a808b09aa03dc10a408b8272022c06180ef022e425a077c13903220462061c10f1d1a022c2298f2508763cdc794838907b603bc0c781171bc607b43b7929b1e66478417780c281df3cdc04584531e4a3ca41ed83890086113c22a843b0272420c89e802701f238e40178337000e03440778f1d18961d2419a8f0f02f604b402f40ef874a0d843a8848c811704e408e8ca11d1a022c07780c2811703ec53a80db01de03e402682b703ae022c1b2417b9e1e07d40ff820303f6066c7768eff1e723b640bd8f1c867f043c746419b9e1e07ec0cd8ed8854b3b641528fc486532d2c13e4327a70e3f342544325a2f2378a142c4c125b23ca20cdcf0f03ea080c776819b1e71092e0b091af1d19081614282b4836f140c217417b82f606dc19f8f0e82f705ec79780e1041a04fc07780f12256019c7368e8d245a3c94794824b088a1b646f141b7858e007c01381b704090c4e168941f0569075e0a481d70915012e106804a86130ea426c807085f71984334848885af49741fe82d685df036c26a84a9002a2ac423142e3a6aa121216bc44506dd06f61a492d123b64a4429081bd07d21652165c4d518f9081e103804a858b06ac12c42a381da11ca14ec4d700250a3e8c48dd509c5006629d8019240909c6250906505c90946317846909564252050c0a116ed08761388a2e83530364128400b801626d2008c14109c9002e00583231779002e0058aab058a002c555831916ae00545dd829b0b6e134451f400b851e08741518bb905360a745dd859b035214bc11d800b00222d5a005c1030cc20b5434382810016189c8d988710a5611ac1a842a385360a745dd862f147e0c3497b429d851e06a414d8015177214ec9ab8bb283530a6c81787db0ee206a451f421d976a0a6c2db8a3f043a09740ef8fed205d0a6e5db829b28820a3a14dc29d177a0a6c1518bb8858b2ee414b831916ad0a6e4da8bb705360ac605c83f885370ac45d789b505362ed41728bbb06462ef425690510fae1af497f918d147d0ac61588663051e0b0e218816f27ed07c616185c903e201d411b42c38b921074358429b976e0a6c158cbb9053a2ef4151c9b5063610f214ec32313690a6e14d92f517790a6e14d8b570b7e2eec43490b525121e2c5d985a10c6a231c51f800b16020c2414e831915550a860c4860109ca09d41398052853716fc5dd8a3f10d24a243c5863f17650a3e02689b484e30a5c52e4239894608e2135c43101ea126c2698bda84d301a42d9426384ea05c207ec0fd04b70c844c040fd93b625a487f87c313ad005e00b80fc8257005c09540b7802e02da12cc017070503ce00b80f284ab005c16141fd802e07f2015c017005506ee00b81ba8493005c13541eb802e07aa02cc01700b1023600b808c846f005c1344141802e0502009c017002502b600b80ac8047005c0114231802e336a115c0170d2908a600b84f6844b005c1e44221802e131210dc01707a107c600b86be83cb005c11241dd802e21f20ebc01705ad074600b89108393005c38941b7802e251a0cac017073502c600b80b08313005c4284187802e216a0bec017191905ee00b892282f3005c6704173802e37a20b8c0171bcd05be00b884282cf005c1314041802e0102084c0170c05028600b8aa8813b005c1d34097802e34ca03fc0171a5d01b600b8d2680d3005c6914067802e025a032c0171eed018e00b8d0280a7005c429404b802e3402024c0170f31011e00b8cfe808b005c1dc401d802e01fa00dc0171145006633887a0802f012493b80450096014c1fb80470032005c00d801d02121ffc47388e506520c9c43088a5106a0974180806c80930114025805307ee019c024822b11bd0126022804b00a60fdc08487ff11e20114025805307ee019c024817126560652024c04d0092019c00d84b500020c4c04e404980ce0124050832300d2019c0508039096a014c03280630362090a050c069008a012c02983f700ce042446f88f111da128c11c830d106901a6022804b00a60fdc023806880cf019c05087ff0213014c0b340a180a62522034c22b11d1019e029804500960fdc18d930b11ea22ac11588ea80a7011c37784b5008e018c034880506360004192843109a63e5421240498a6a2012023c04702120122023c0a1008e12d405c853500a6019c26c84d702f2202a033c0a100a6012c02290b7045606ac3ff404782de019c023804b0142011485b873b00a6202c3ff819524e608aa023c0a100a605bc0258045008e117485b84d904561ffa0b7c0a10356014a050c0530662014c19a804900ca018c02981b1063622ac182817a80a7012405080530213129446440a180960114049c5cd076e0ffa029c0630096011402390d900a6024c22e86b70fee237414d879511b6183c0b78dab07ba353a049c053012612d486c8067009214d43ff880b0212012c434881506d61adc3164053812612d403380530a6a1cea029c0930096014c48b80670142012c218804708ca19a4324845d08ce0074034835d26b601240b98153102a1fec2d38ceb03ba4d644084173852e22aa049d0d900ce1adc049894302e31a0417241678096011411541099032146c18687ea80cf019c49340a1900a0114023819c80cf0c7403380a1096a483c0258045216e042497a80490032005c0ac81891032)) (q (ReplayFast.packedGroup 6 0xbc0198f251e6e16f425f88491d621b9c37580e30c661d2c1b48da7005a11c41468253059a01349fd8f0e8067009c6f1800d1e5e001473680091c720e2c34b8f36805f0f640138de3001a3cbc0028e6d001238e407585bd10921b9c36b808100b5009e01884b5001a3cbc79b84bd1e52009c1c2838b023a4b22013c00d1e5e00c479b84bd1e52012406c84bf1d6200142de8e6d001238e40758123005e00fc02583d907de3c9402e8c4b1e3a00cc013405d801a00142de8f2f1cda002471c80eb0e921bac424404b801238e495880b5011501260068f2f000a16f473680091c7203ac42486e30db6059497e4033874607bc0cd8145003900c60028031001a16f2018c00d1e5e001473680091c7203ac6e3802d801a3cbc004839507220e641c58f291e3a3ce4792809104523c3c0028e6d057e06f4776400d805a0034792402d805a002479b80911e52141c758803b000a39b471c83c506490036004802d04fa141c96e800d000e07cc10081f91dda3ce402e8ed8801b00340168eb1007612d40028e6d001238e4091802f007e024479480310d961bc43d7403187120e3c7928f1d06924be2016c00d09aa002400fc5b90429003600680051cda002471c801f074a0e7c792802d0f46112479b402d9e3a3ca40028e6d0dce1d149508f36803f003479480051cda002471c80eb0246007c0a38071091a10ec33581110dd21b9c39480311e1e00b415f8eed040e001c0ff82ce8063001473680091c72048c017803f009219fc0038f3901a20e5c5fd402d851a001473680091c72048c017803f1e1e42ec025800701a207fc7ba9299072e3c7431c8f38803f007c7468eb10012141c79b828505c9007e758800902b638e2006c00d1d1a0024061400d801202440a380e3031a06c2004c009005a001473680ed001200c4794801f001a0c240028e6d00ca3cba006c00d1e5e00240188f29003e0c22006c00900623ca409f800d1bc600cc7998193018100ce0068de302d645e46d3400d8012003405f91811b4d003604180051cda04a437386d70dc603b400480311e52038c09f803f1a8608ec0558eff00ce3ce48b88ed9041a00741d1839d1e3a3c94019834505ae07dc00685131dda06cc0f340ab800a39b409486d7001200c479480e3027e08fc77680cf1e720e64100825300b74bb46d340318012016c0188e8d017a03546f180ab1e5e001473680ed1e6e16f41ef9275109102ae004805b01b6369c03b80311d1a05ac0748f3280b7007c004805b015613544c68462815700c402d807b8cda125202dcf2f072a0014736803f00b604a40778da723ba1b840188e8d01da01962de884880b7016c0778da680b707bc004813f00b60f1c78e807b0336019415581011e71016e02d8f2f072a001473680311d1a03b407b8107082216f4055410781f23cba07bcf2f01ee03e625e8f3681ef016c7978395000a39b40188e8d01da002409f8f370b7a0a8c424853f0dce478479c874702f6062c9348f2481df2224004401f80121d9c00f40c189ae425a00fc0c11e5e10ec0028e6d1d1a03b442486eb0e9604a400f8f1d072211bc21d80c11e5e00147368e8d01da3cdc42486e708ba007c78e83910252002409f803f096a12f47949097073a086c97681ef1b4e1e441298eff1bc6011c11e40c1803e3c7421d8009000a39b43b380c1073e0ea423a8f251e523cdc95083db0e721db494d8f33231212a45d491588183093400480e91e66007c78e843b027e0014736845105c63cdc79284d9068a3ca411983db0e721db494d401f8876002406083a501d23ccc00f84d91e523cdc07b84511e4a0f6c94d876d0e7203bc94e40f7849a030200fc00901820e9409f801e81d304fc26a801e818f354426d40c1800a4a2422e40318ece0022016c7671d19009e35d86e1109100267588f37001212d426084bf1e523cbc1d48658803f0b8c126400985ca00240a180051cda3ac479b801f0876041c938824d004e03a474684511a56058479286e71e661d1426992f91e523c741ed9284803f002479b8143000a39b4758810724e20934013801f01d200b47928449052234ac81486e725f23ca43a292a11e3900b61cf82fb20c1002612c82e4800b00140048031005a030408d8259001d03060168031000a0244021c4e305c900c60028eb11e6e12fc79784c11e520ea400484b5018100b6004800511e60ca2004cf37000a3ac40048f2f097e03da004c4531e4a113c22a813d018e00147588f37006203dc26084bb1e523ccc1d4848d005a00ec0048387064e3c72004c66b008604f40028eb100123ce433f80671e1e001c0ff8165121d002609e800501f23c3c004809081f314bc163868302060132016c0c7027a00147588f3701ee130479483a909763ccc016835b095103de06382e4806300bc01882a51c71031e07b8005018e138c8e0832881ef00140cb832881df0d0c97c40c7800a09642698f33000a04f4758824b0121030609e84848077031c06083251b4d001601d80051c7245e407c408b948a3a32002c0ef1e5200146f180c501163cbc71c812f005e03bc79483951e6e12f407b843b066a0cdc787800703fe013a07cca45067d03be07b81191d1a03bc08b91e10187030c71c40ef81f203ba08ec3ef1e49046607c80e318a103e619f84d727ae03de0c8917e81df04e484b40c3a5da) (ReplayFast.packedGroup 6 0x3d47f9810f022e10c4026816f25de0962011c1971f020ef40118431022e024400992ef02560132035cf9701ea043c8e0823520d9018e08791c104b100863368d54803306fc3cb40158032013400a8021067a022a00ac08b003201348608015054e26444ea91f912d100561888019002a025c6e2804d1f5a43042d7804705d61244031942100ae153a031c6c500c6020488d90310b9a108c201401980d60c6ca2089d9001601ac1728021011602bc18a808b0042040c140831b00ee025c25784a100f2167432580190b6e0c6400a920522ce14bc29c815d282608bc2d8825d0922259c4b5810512e101de25080790c96410c3ed8771240a14e44eb914b13a101ae0458021002a5104356833900160a5c17284090b3a01ac25684af13462dc4a3f892516ee04843d6406b85ca12849e1945f0fb6119c5318771240a14e405089a2804301ac0108a6080d70084417806b062a01344ef406b800a0c045bf403786420c8c85185d7076e4d0402c80770fca1c443da4021804220bc04c804d13460264026882f001601c4253805909e601ac35080370146276201bd0ff002a172c9078047006e13f494783ab0352159c049861280d709fc045801501320c8487f804d06ea028c594806b1862251456440a3802a03f204cc01528820c8c07e89d8804300849ab92288043008419090ff105e022c5ba8b25184e02645624021809a20bc02c85b10c823f349928021004a2e8c051810b166d026617e8ab48117022c00a89da81170054045831b16f5022e045801514b9022e00a808b06020c540024091864606440d58337034e024419a818d0636026421885631f023e4c6528ac30ec20ba414b846c81330cc419a831f031a46cc02691ff04a9024600a81ab031a4f5201cc03904b101e6256846928bd019600e81790df501260238abb050201242d582f70c022f6c0819271056e0524946846b29121fc400e831911de204a024c31b0502012415b8335012101260248079235e025a024c049027e01a484b404980ca096404c810320960c7403280488133031406080c701c60a0404c82f6818f0a0406082f7018e0b4418987671675031e062828101820bdc18d906d00ca00741ce845c8183031414081030446031c060822b03a60ccc15a40c7850216342c380c5018e03240718335003a1bec9fc40c98502031406480d1862601a2064c10320960bd42c984b8818f0eac2fd40c580ca0b4c282813f018a0d02032c28100ca3e741408065056e052415d820f02e501960a1806502e60a0418d91ed0625019618d91ed00c90306109871680cf0964121800e80af051402b405d8b02316a02bc33b00ae0054059405785be015c060918100cd015e19d8005288e013488d833b2552015c87d805c81830cec059c05d0009019e19d804d066e00542ef82df2842082410b810d000a02cc0338ba7012e1852033cfcd009a030421286a90d4e019c30b925e81674eec060810880cf10540268337033e18542b08ba70a3a030403380b280af10542538056817739d40bb8f1880ef43a405d889500ee235204ac0e319b1011e062809504e6031c0a1866d008e05f41d68d650925031e99e80950f4d031604a833709be0b64172409ba67a0fb204ac32f012a0cdc2108095066e4cf43804095812a4cf419b832f0521025619b927100260b949a2927101e20cdc12185f50bde0254137832f01360bd40e0804d0d71026e121812705b100a63318255013600a2061c9e7140500ee116800a803700ec0c4849d09be138420f801a817f062405c82dd05b602fc034941c817f0b7403482a0817b4be4063401b890205c488280bd08fe124c00d8d52817b005426a80ad01720fe44ee40b58026052c17240ab81a203246d840a582821382044c30f0009020e13f86570529011623b82c480530c8c3318151029e10c4095816f227e254c16a8029249611eca1d82b30436065c18f808908ca08840b18045036e0d9c2ca4071a40e019c0cf807100ce067c5478067033e20349038dc480e34c843474067a40e019c1889343264205fa033c083002a481c026827100e243ac160806708ce022c4b4864b009a27544ec81c71321022e02689da80cf020c25082e500ce0cc481e4067a40e020c02690eb255a1284172806709c901c600a8083240e013487585af05d601c495683630e5e0cc49dd40838106027c903804d12d1020e5298ec6810301dc03a80e301c2100a038d2ed267a02949d3860100ee01d41e64067a5da23fc3974033862e00ca032c03b061e0222025c43706a500ee01d833704ea09cc199804b13190176026830680ab01540dd405b89a60a72001c1250005014e0988266807700ec19b85308077014c13983330286098c01d8d531aca49c424c4053866e0ccc34485f7096e09d413982e50097014c00980d70d11012625481d0808b0ccc13a827307ca1a240b892b704de4f1c2ae81370cc636340fe81d911221ec408981150656059c2f681c3008a3ee201dc06702fa1a22019c415000900c631486230276320a017c6dd12e900b62ac8688804f295c180830d172100367fd8305060229ea004c3ad06f10016002800900763ac2004c0050012378c05f8da7018a205a004d179000a369c06483371dfd00160068f2f0062001407c8f28800b009c6f18031096a003479780051cda002471c80eb0246))) (q (q (ReplayFast.packedGroup 6 0x16a410f860d0d1a193429c82c9257a0efc9b5866f0fc2097c1308347010a0e2c09a83b300bd005601280148057480c7c78776804b129c038800a800312d400481e50001008e7ea8073203d005e4ef89b3002d00761868968802f0eec4ed4003800600e2009d47d19010026004801306620962009d03d002e0074009800904b2018c3b38335231e0adc0194013802e0024001843101ea126c253805b002616142c583370bfe008c0068004804703d400483310025005e004801d063a43ec00b80f5012e0cc404640178012096400e801702aa002488a806c802f055487d831d0012007404691e1002e0cd42824017a1f60bb40594009803a000c218847708ea005c17090fb004619a4313803100c605540ab84651a520a1c32a8647004a002402d921309e9009619b80f300ae151c0f081cd0431008e00b80030062009422a801705c2000c218815500463fcc03f800909b20cdc015400989c2002483a4023802e000c02d84d500760c3c01184f48077135400b805b000613d40248022804b005c0018031004a0bcc32a403185c210c407a849b012e016c197802b97b641d2012c477002e43ec32384790006009402a84f4804b10c400e806308ca005c31382e108ea000c1be931500b6135483a802388f211d40f58109235a1b1200bc475003a10c402c80170cce216487f93a906fa30d4a3b862a802f007402c847908ea11dc2188023004a07ac135806308ca00ac1be90bf00aa4c4c323808f002e1952015c025003a07ac1358063004611e423a847703e215d42c285af0c8e3fcc99080ff0caa016c26a81590212023c2a680e70061009600e84770006034a011c01d08ee000c3348023067211e423a81eb004a3fcc02d84d502120cac1a09103049100962c2858b17b6441411b8095042e31ca011c4510cd2007423c847508ee000c195832f067200d413585cf04d201d4865802300b63fcc2c98cc72209008e084820b02d900762188091003a02e412c847508f207ac026826b02a2053c93880230c4619a42288025005624fc7f9805b0082467c19682b8805706540e781cb00d22eb2012c0b9012203441a082bb00822f6c157919f00960272011c01d01220964026802303d609ac938815127e6040c23a80b906460c6c0018431096a11941a6816f0caa07747f982790506016c0209291033200941a0829f23ad009624e814d02060be419684272642329c0ed856703de009400583b10056170c136821d0b4e00ec5bb8b7b19d62dd201dc5710b3100ae6218b7f14c218c41814025912622ec43c8ac3081e15aa011c1eb032e09aa00ec3230636000c00e84770671007604882588013107420f8ff30b16164c2c293151f2e10c4036847900d20074004862311524afc232401d8b16164c0049105019e115a004c0b1116a083429486230385000e015847908ea177400e85851fe6016c253802500464de401d9321001200fc0014009a4e216142c0892525c646dc1fa88830ac2023c1da845109fe072432a803302a6005a001c5dd003a16147f9805b005613540119379004a00ec99088a124e211e423a8581094e12d421d8a5905ce013c02e84ff0a0215ac1c7806b2206220c2b48893001207bc52581a100060902035c43105f6077435a831680bb191c2b090f100fa452c17d852d009a0ddc00b404f82a201aa01dc025264200ec01fc025003a161401592711fe613541f6403b804a00742c2802b24e23fcc26a805b00dd00ae00e85851fe6016c253802500464de421884b50876504422e918f00264a24954876700560cdc445803f07ce2344003888b0156093c094800b009e0804661402b8ece4aa42c085870bba0e842b484291f761fc41088007038600cc0a9815502ae00ac958805d12d209740f18edc803b009401193790bba10c400e92a900765044247845f08ba01b402d9289265a147c0058bd5198500ee01d8025003a4aa4011843b09aa49c426c8f9725623d7c6f98f6b07be0f5201dc025003a4aa401185dd093a3e5c98a80bd00da021c01d406da62a3e5c218941108ba4afc26d401d804a0964938801d00b64b64547401d804a4c84011806d00f201dc012815302a21384248825924e211e423a93790bba01341738323063e0cb419781b900de039c2ca807d003a151c2ed407da70e07742b04079804a06640364077804a01b40a8814f04b201340cc8103093e0a0c550406d80da00942708491094e0964938802326f212d421d8077011e10c449282e700f20fc41b9845105e204ac01940798bba14944fb92db0b1101de1ec889b07ee4a2452c89430ad612cc1c7876d0ede1b943a38577081901b6012825924e201ae4ca8a58804b008c9bc85dd086203d424d805b0b0a162c012801308ea24fc035806d0516462412681030cd2491c09984c680db177403681330f2d01b68c4824d020619a415e406b8862126c07a85dd004a004c49f84750b16161402d8f9300464de40ce917900d61c94026810300da452c15e406b833a3e9412340258862126c1de85850bba03d47c9802326f21354a08848f08ba133c99685e900fa0244945805b066e2e9c2268a0b051e47840b48025119e00140f482a90175008e01185dd00d610c40318f9300b644f4005807900ee1e3203cc00b00461774035843100c63e4c24d83bd00b644f4945930500ef10144e040238046) (ReplayFast.packedGroup 6 0x4dc63c91ff205a33742978065038a1f6c243802d212212b40209319004d005e17c801700360974a128a9a8037195c81687d71f1a006c50493230091006e5188239007d005e17c801183aa027c00884a3193a1f147db920301962862008c05704ba01aa006c0450a69002619180038006007400b801b001201c4006831d00220cc400f82ff005d007e01880168037003400e8017071a00c2001c40100e200342cd8017003a0c8418e8003003e06b4198800521fe023c18289db16ee048454d4003801a00740018016801b00740068070802f01c400e801b002e00d200dc9df003a01c400d80250046014c4c88657061647da012c01d00e2006c2db89a300e213444b4401d803a009418e8032805f24dc0024025804a007600e89de804b43fc012804b2072009418e82e500e21a3401789c1064200dc01c85a7224e0ec412887cd134a27943908982807327041908037175e01c4317804b008e11a44dd897d06ae01844dc905900861ef40c2803c806f016c18e8071135a305c4ff898900c21e247c69436805f0c7401b4025805e00ec4ed80390ca2017c03882e5004a22c4031806789461752031c31d00e2276c3e5876b0c1214e41908062804b276c18e80710c5e166c4d288071012279413f84a3060a47d414987cd0f961f14012896a807300bc02f831d0076276c17280710b360c8401c89c1094617543e786c1087226940658982807350d402f402f80be00ec17281b5063a01c44ed83210ca2018c017803880c701c42cd898701962dda02fc071002e00ee00e803b05fe277a01dc01d0076277a00ec01d05ca01ec038401d80e200744d1808905ca01c44c887e30f8a3de432b827b013218dc285856f138210b403f405380e218dc4c8403b8bba00ea006c0530019006e00d800c806b00d4006405d8562003202dd2f50019011e023800c80b319dc0064055830e0032025c5cb0019010e2d6800c807b17ec006402b8c020032005c00b010d004e19a80150d0900364ec831b13b2004c0068323182a2de461e83f905ca12b40158a5a8027276418d803d0012004c1728c3d00f62de201ec323001200ec01e814d00f900f60098c39063a2de41908ac900120b94630905d0fa2449c14d403b863a3e2432f809d0862323c87f846500b22a5a011d2b9061e0b5404b87670043003c1a0401380da0c8c83a82e10042020c02680131872198c049402180420c6c036402180da018c02a802100b6008c03a84ad0076017c045814d014e0c7c02e403b8096403c3ed8753203200ea011c3f900d90086191806c801f0cbc19b800f04fa0a4401080230a1100861978337001e0a4401e8047000a01dc18c8020807b0cbc19b800f0522011c18f804d00ee008e197803d0d4a01a2007c337065e003c12c92710841003e0398047007a0cbc19b809b001e001412b80430c9e0374011925b0925010e89e92710702100496c80b5292e05d472b8ec90886030c4f680790b360f0a007c09b00860cbc0028333063e01340cb8227001e0cdc938806725b2052c0ba8a3c8137011c197833724e2026c07280a3014a0c7c0268197231e0c4c13b40a5865e008400240a3866e0ccc19792dd013600142be927106361ea4448845d016a276c967817521a5026e938838080870cbc0028333066e3aac0c0815f02ea3a1c6d092d924e21c740214077841a02a2039c337013501a619b806900e6193c11280dd24b63fca039c04f00d301a4041807080d301a4182800480d301a45bf8069000a0c3410e406988160ccc102404180d2010403b831b00e501de03b85c527dd027e2cd859f00ad024602782d881030054048801f07a615b200ac01f08c60054040804d034e027a050c18d066208c204fc335028e0cc405b8b6a8103461400fc0090662135400a801e80a700d400dc01b096a177497a80470312001c0568ec7019a02fc78a81ff00a604c48c681a10f8a1bcc7bc870f04ca40bc4ef4035801201c405089db006a27044e880810062277a040c62f01024f7a01ac00913b601c431780a1082e4c4c01a808122f202949448f7d033e08b43e784d50dda27444b4809f061a36e46d48db30306110c0a688011f2603ec91740a18bba0a6a04ed3a921fe0a6204cc4b5013101ee251807a811f096400490ff1f12450418e8331066a047c34489372392037c4e84083896a002429a400b8942002a037ca5d13b6020c026808f04ba2bac03785b7061a13440448a9a811f023c1978006811f001418d808e81070c8c4ed407b860a020a017c5390b36466c09081df20b214643de84c30c11005600a81af1f8100560178535031a12d400a402f8ece0b2c03d402189da00ba00ac0150041004e00a80128133005431d4033802a00ca04ac015294d009e00a8026805f00540174093802a0b0a047c0150489023600a84e68117005490f4087802a3322042c01514d9003600a800c81030054457407f802a50ba03ec01527a901e600a89ea80ef00545694075802a318a039c015170d01c600a89dc80df0054574406d802a2802035c01515d901a600a8c5880c70054629405f802a301202ec01515c9016e00a8c8080af00545414055802a2e52027c0150951012e00a8bd88093005450b4041802a29a201fc015147100ee00a8a7a80730c8c12d4031802a27744ed800b063a268c190850d130100963b5877120b2)) (q (ReplayFast.packedGroup 3 0xa243c684c1075a1f4c09e910f272a10ec2654011a5da003a006c00d000b000c0028009066a0282007c0090f2d003613e8009800e013c0d2880d00120cc4506400b80aa1a22004c0070015000600180010099001e0418002800b0134001400180060c7c0078009000a0004041898f000d0006000800d05c9000618d831f001e001c03780510fae1af400882ad0baa0be4042849d00010046037808d04ba0a5c01f400580060c6c18f800f00120014003806f002201443eb86bd052e2a6c12e8067007d004604a8010800b0b54001831b063e003c0048103000e00a400b8021000a068c00a8191034e004c04a91450d12) (ReplayFast.packedGroup 2 0x30002002400292d9000e2a3c9388000800f001c027400580060014003804f06bd00260018005000e0242002c00705c9000e001818d0003000c002800d0002002c00780090af5003e000800500ba013a005c33b0102002a002c005000e004400791790002011c004800300b20674172802b0032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27932 : (runProg 6 (evenMask 217) (s27932,get4 s27932 0) p27932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h42 h64 h78 h86 h91 h95 h96 h102 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s27932 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4081 u15 15) u42 42) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z989 4),(R Z5052 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2030,Z5737,Z2030,Z2030⟩,⟨(R Z2910 u128 128),Z7053,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4273 u42 42) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1268 121),(R Z5191 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2287,Z5871,Z2287,Z2287⟩,⟨(R Z3099 u128 128),Z7310,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z436,(R (R Z4565 u42 42) u106 106),Z436,Z436⟩,⟨(R u14 Z1508 14),(R (R (R Z5353 u42 42) u102 102) u106 106),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2598,Z6362,Z2598,Z2598⟩,⟨Z3534,(R (R Z7666 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨(R u14 Z672 14),(R (R (R Z4927 u15 15) u42 42) u106 106),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1816,Z5552,Z1816,Z1816⟩,⟨(R u117 Z2737 117),Z6783,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4124 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z5078 u42 42) u86 86) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2077 u102 102),(R (R Z5771 u42 42) u106 106),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u121 Z2937 121),Z7085,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4373 u102 102),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1317,Z5229,Z1317,Z1317⟩,⟨(R u14 Z2363 14),Z6062,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3204,(R (R Z7410 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4585 u42 42) u106 106),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u96 (R u95 Z1588 95) 96),(R (R Z5373 u42 42) u106 106),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2649,Z6542,Z2649,Z2649⟩,⟨Z3579,Z7749,Z3579,Z3579⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4968 u15 15),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1854 68),(R Z5656 u102 102),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2758 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4166 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1151 u31 31),(R (R Z5129 u86 86) u102 102),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2194,(R (R Z5787 u42 42) u106 106),Z2194,Z2194⟩,⟨(R u121 Z2977 121),(R Z7160 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4420,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R u27 Z1363 27) u31 31),(R (R Z5268 u42 42) u106 106),(R (R u27 Z1363 27) u31 31),(R (R u27 Z1363 27) u31 31)⟩,⟨Z2463,Z6182,Z2463,Z2463⟩,⟨Z3337,(R (R Z7478 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z586 68),Z4682,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5405,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2692,(R (R Z6698 u64 64) u128 128),Z2692,Z2692⟩,⟨Z3642,Z7803,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5002 u15 15) u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1929,(R Z5675 u102 102),Z1929,Z1929⟩,⟨(R u53 Z2819 53),Z6904,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4212,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1198,(R (R (R Z5156 u42 42) u86 86) u106 106),Z1198,Z1198⟩,⟨Z2239,Z5843,Z2239,Z2239⟩,⟨(R u121 Z3027 121),Z7246,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4529,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1447,Z5305,Z1447,Z1447⟩,⟨(R (R Z2504 u111 111) u128 128),Z6294,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3422,Z7567,Z3422,Z3422⟩⟩,⟨⟨(R u14 Z656 14),(R (R Z4905 u15 15) u86 86),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R Z1762 u106 106),(R Z5529 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2713,Z6743,Z2713,Z2713⟩,⟨Z3692,(R (R (R Z7841 u64 64) u111 111) u128 128),Z3692,Z3692⟩⟩,⟨⟨Z947,(R Z5022 u15 15),Z947,Z947⟩,⟨Z1990,(R Z5707 u102 102),Z1990,Z1990⟩,⟨(R Z2880 u64 64),(R Z6998 u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4087 u15 15),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),(R Z5056 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2044,Z5750,Z2044,Z2044⟩,⟨(R u57 Z2917 57),Z7064,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4285,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1280 121),Z5197,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2292 u106 106),Z5966,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3103 u128 128),Z7358,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4570 u42 42) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1518,(R Z5358 u102 102),Z1518,Z1518⟩,⟨Z2607,Z6422,Z2607,Z2607⟩,⟨Z3540,(R (R Z7684 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z732,(R Z4934 u15 15),Z732,Z732⟩,⟨(R u4 Z1825 4),Z5566,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2742 117),(R Z6790 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4133 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,(R Z5087 u86 86),Z1077,Z1077⟩,⟨Z2081,(R (R Z5775 u42 42) u106 106),Z2081,Z2081⟩,⟨(R u121 Z2944 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4382 u42 42) u106 106),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1326,(R Z5247 u102 102),Z1326,Z1326⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R Z6098 u64 64) u128 128),(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7439,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4596,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u95 Z1599 95),(R (R Z5378 u42 42) u106 106),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨Z2661,Z6634,Z2661,Z2661⟩,⟨Z3586,(R (R Z7758 u64 64) u128 128),Z3586,Z3586⟩⟩,⟨⟨Z793,(R Z4973 u15 15),Z793,Z793⟩,⟨(R u68 Z1862 68),(R Z5660 u102 102),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2762 53),(R (R Z6862 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4178 u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u95 Z1160 95),(R (R Z5135 u86 86) u102 102),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨Z2207,Z5800,Z2207,Z2207⟩,⟨Z2999,(R (R Z7169 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4476 u42 42) u102 102) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u27 Z1396 27),(R (R Z5273 u42 42) u106 106),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2472,Z6210,Z2472,Z2472⟩,⟨Z3352,(R (R (R Z7487 u64 64) u111 111) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z592 68),Z4690,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1689 65),Z5411,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2697,Z6716,Z2697,Z2697⟩,⟨Z3651,Z7810,Z3651,Z3651⟩⟩,⟨⟨Z885,(R Z5008 u15 15),Z885,Z885⟩,⟨Z1939,(R Z5687 u102 102),Z1939,Z1939⟩,⟨(R u117 Z2833 117),Z6934,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4230,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1213 96),(R Z5163 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2248,Z5855,Z2248,Z2248⟩,⟨(R u121 Z3039 121),Z7253,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z387,Z4540,Z387,Z387⟩,⟨(R Z1473 u31 31),Z5310,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6310,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3428,(R (R Z7587 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R u14 Z660 14),(R (R (R (R Z4911 u15 15) u42 42) u86 86) u106 106),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1773,Z5533,Z1773,Z1773⟩,⟨Z2717,(R (R Z6747 u64 64) u128 128),Z2717,Z2717⟩,⟨Z3729,(R (R Z7848 u64 64) u128 128),Z3729,Z3729⟩⟩,⟨⟨(R Z967 u91 91),(R Z5026 u15 15),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2004,(R (R Z5712 u42 42) u106 106),Z2004,Z2004⟩,⟨(R Z2885 u64 64),(R Z7013 u111 111),(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R (R Z4050 u15 15) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4100 u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),(R Z5064 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2056,(R (R Z5755 u42 42) u106 106),Z2056,Z2056⟩,⟨(R u57 Z2926 57),Z7071,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4294,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1300,Z5204,Z1300,Z1300⟩,⟨(R u109 Z2330 109),Z5990,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7387 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4577 u42 42) u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1530 96),(R Z5362 u102 102),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2611,Z6454,Z2611,Z2611⟩,⟨Z3550,(R (R Z7722 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R u95 Z737 95),(R (R (R Z4942 u15 15) u42 42) u106 106),(R u95 Z737 95),(R u95 Z737 95)⟩,⟨(R u4 Z1833 4),Z5575,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),Z6798,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3793⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4144 u86 86) u102 102),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1093,(R Z5106 u86 86),Z1093,Z1093⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z5779 u42 42) u106 106),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2948 57),(R (R Z7127 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z327,Z4398,Z327,Z327⟩,⟨Z1334,(R Z5252 u102 102),Z1334,Z1334⟩,⟨Z2418,Z6122,Z2418,Z2418⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7452 u64 64) u128 128),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4616,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u95 Z1635 95) 96),Z5387,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2667,(R Z6662 u111 111),Z2667,Z2667⟩,⟨Z3594,(R Z7763 u111 111),Z3594,Z3594⟩⟩,⟨⟨(R Z806 u78 78),(R Z4978 u15 15),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u53 Z1874 53),(R (R (R Z5665 u42 42) u102 102) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2784 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4185 u86 86),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u95 Z1169 95),(R Z5146 u86 86),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨Z2223,Z5809,Z2223,Z2223⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7191,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4505 u102 102),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1431 96),Z5281,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2480 u64 64),(R (R Z6230 u64 64) u128 128),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3359,Z7496,Z3359,Z3359⟩⟩,⟨⟨(R u109 Z640 109),Z4713,(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u65 Z1700 65),Z5416,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2701,Z6732,Z2701,Z2701⟩,⟨Z3674,(R (R Z7822 u64 64) u128 128),Z3674,Z3674⟩⟩,⟨⟨(R Z911 u86 86),(R (R (R Z5012 u15 15) u42 42) u106 106),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1947,(R Z5695 u102 102),Z1947,Z1947⟩,⟨(R u117 Z2843 117),Z6946,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4249,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1218,(R Z5179 u86 86),Z1218,Z1218⟩,⟨(R Z2266 u42 42),Z5860,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3074 u64 64),(R (R Z7289 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4552,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1481,Z5329,Z1481,Z1481⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6330,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3471,(R (R Z7626 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z4916 u15 15) u86 86),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1799,(R (R Z5542 u42 42) u106 106),Z1799,Z1799⟩,⟨(R u53 Z2724 53),Z6768,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3756⟩,⟨⟨(R u4 Z973 4),(R Z5037 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2016,(R (R Z5716 u42 42) u106 106),Z2016,Z2016⟩,⟨Z2897,(R (R Z7030 u64 64) u128 128),Z2897,Z2897⟩,(R Z4057 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4112 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,(R Z5072 u86 86),Z1018,Z1018⟩,⟨Z2065,(R (R Z5759 u42 42) u106 106),Z2065,Z2065⟩,⟨(R u121 Z2932 121),Z7078,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z225,Z4308,Z225,Z225⟩,⟨Z1311,Z5224,Z1311,Z1311⟩,⟨(R (R u109 Z2346 109) u125 125),Z6022,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R Z3181 u64 64),(R (R (R Z7396 u64 64) u111 111) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4581 u42 42) u106 106),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u96 (R u95 Z1581 95) 96),Z5369,(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨Z2635,(R (R Z6490 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3570,(R (R Z7732 u64 64) u128 128),Z3570,Z3570⟩⟩,⟨⟨(R u95 Z745 95),(R Z4949 u15 15),(R u95 Z745 95),(R u95 Z745 95)⟩,⟨(R u4 Z1838 4),Z5584,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2754 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4150 u42 42) u86 86) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1101,(R Z5113 u86 86),Z1101,Z1101⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5783 u42 42) u106 106),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2955 57),(R (R Z7136 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z332,Z4412,Z332,Z332⟩,⟨Z1338,Z5261,Z1338,Z1338⟩,⟨Z2456,(R (R Z6166 u64 64) u128 128),Z2456,Z2456⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7468,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4665,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1643 96),Z5398,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2671,Z6674,Z2671,Z2671⟩,⟨Z3620,(R (R Z7768 u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4996 u15 15) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1913 117),(R (R (R Z5669 u42 42) u102 102) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2809 53),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4190,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1183,(R (R (R Z5152 u42 42) u86 86) u106 106),Z1183,Z1183⟩,⟨Z2235,Z5816,Z2235,Z2235⟩,⟨(R u57 Z3013 57),Z7227,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4513 u42 42) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1436,Z5294,Z1436,Z1436⟩,⟨Z2498,Z6250,Z2498,Z2498⟩,⟨Z3390,(R (R Z7530 u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R Z646 u78 78),Z4722,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1734 u42 42),(R Z5523 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2706,Z6738,Z2706,Z2706⟩,⟨Z3683,(R (R Z7832 u64 64) u128 128),Z3683,Z3683⟩⟩,⟨⟨(R Z916 u86 86),(R (R (R Z5017 u15 15) u42 42) u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1977,(R Z5703 u102 102),Z1977,Z1977⟩,⟨(R u117 Z2848 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4265 u102 102),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1235,(R Z5186 u86 86),Z1235,Z1235⟩,⟨Z2275,Z5865,Z2275,Z2275⟩,⟨Z3092,Z7302,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4556 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1500,Z5336,Z1500,Z1500⟩,⟨Z2582,(R (R Z6346 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3527,Z7641,Z3527,Z3527⟩⟩,⟨⟨(R u14 Z668 14),(R Z4921 u15 15),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1808,(R (R Z5547 u42 42) u106 106),Z1808,Z1808⟩,⟨(R u53 Z2729 53),(R Z6776 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3763⟩,⟨⟨(R u4 Z982 4),(R Z5042 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2026,Z5732,Z2026,Z2026⟩,⟨(R Z2906 u128 128),Z7038,(R Z2906 u128 128),(R Z2906 u128 128)⟩,(R Z4068 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4082 u15 15) u42 42) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z990 4),(R Z5053 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2032,Z5746,Z2032,Z2032⟩,⟨(R Z2911 u128 128),Z7057,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4274 u42 42) u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1270 121),(R Z5192 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2289 u106 106),Z5954,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3100 u128 128),(R (R Z7342 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4566 u42 42) u106 106),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1509,(R Z5354 u102 102),Z1509,Z1509⟩,⟨Z2599,Z6394,Z2599,Z2599⟩,⟨Z3536,(R (R Z7672 u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨(R u14 Z676 14),(R Z4928 u15 15),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1817,Z5555,Z1817,Z1817⟩,⟨(R u117 Z2738 117),Z6787,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4125 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R Z5079 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2078 u102 102),(R (R Z5772 u42 42) u106 106),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z2938 121),Z7088,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R Z279 u78 78) u86 86) u102 102),(R Z4374 u102 102),(R (R (R Z279 u78 78) u86 86) u102 102),(R (R (R Z279 u78 78) u86 86) u102 102)⟩,⟨Z1319,Z5231,Z1319,Z1319⟩,⟨(R u14 Z2364 14),Z6074,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7422 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4586 u42 42) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u95 Z1589 95) 96),(R (R Z5375 u42 42) u106 106),(R u96 (R u95 Z1589 95) 96),(R u96 (R u95 Z1589 95) 96)⟩,⟨Z2658,Z6562,Z2658,Z2658⟩,⟨Z3581,(R Z7751 u111 111),Z3581,Z3581⟩⟩,⟨⟨(R u96 Z790 96),(R (R (R Z4969 u15 15) u42 42) u106 106),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u68 Z1857 68),(R Z5657 u102 102),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2759 53),Z6844,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4170 u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1155 u31 31),(R (R Z5131 u86 86) u102 102),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2196,(R (R Z5788 u42 42) u106 106),Z2196,Z2196⟩,⟨(R u121 Z2979 121),(R (R Z7162 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4470 u102 102),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R u27 Z1364 27) u31 31),(R (R Z5270 u42 42) u106 106),(R (R u27 Z1364 27) u31 31),(R (R u27 Z1364 27) u31 31)⟩,⟨Z2465,Z6186,Z2465,Z2465⟩,⟨Z3339,(R (R Z7482 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z587 68),Z4683,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1659,Z5407,Z1659,Z1659⟩,⟨Z2693,(R Z6702 u111 111),Z2693,Z2693⟩,⟨Z3644,(R Z7805 u111 111),Z3644,Z3644⟩⟩,⟨⟨Z859,(R Z5003 u15 15),Z859,Z859⟩,⟨Z1931,(R Z5676 u102 102),Z1931,Z1931⟩,⟨(R u53 Z2820 53),Z6910,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4213 u42 42) u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1203 u32 32),(R Z5158 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2240 u111 111),Z5848,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z3028 121),Z7250,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4530,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1469 u31 31),Z5306,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R (R Z2505 u111 111) u128 128),Z6298,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3424,Z7576,Z3424,Z3424⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4907 u15 15) u86 86),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5530 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2714,Z6744,Z2714,Z2714⟩,⟨Z3719,(R (R Z7842 u64 64) u128 128),Z3719,Z3719⟩⟩,⟨⟨Z956,(R Z5023 u15 15),Z956,Z956⟩,⟨Z1995,(R (R Z5708 u42 42) u106 106),Z1995,Z1995⟩,⟨(R Z2881 u64 64),(R (R Z7000 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z3935 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4088 u15 15),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1006 68),(R Z5059 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2046,Z5751,Z2046,Z2046⟩,⟨(R u57 Z2918 57),(R Z7065 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4289,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1282 u91 91),(R (R Z5198 u42 42) u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2293,Z5970,Z2293,Z2293⟩,⟨(R Z3104 u128 128),(R Z7359 u111 111),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4572 u42 42) u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u14 Z1519 14),(R Z5359 u102 102),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2608,Z6430,Z2608,Z2608⟩,⟨Z3543,(R (R (R Z7686 u64 64) u111 111) u128 128),Z3543,Z3543⟩⟩,⟨⟨Z733,(R Z4938 u15 15),Z733,Z733⟩,⟨(R u4 Z1827 4),Z5568,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4134 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1087,(R (R Z5103 u86 86) u102 102),Z1087,Z1087⟩,⟨(R Z2082 u102 102),(R (R Z5776 u42 42) u106 106),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R (R u121 Z2945 121) u125 125),Z7122,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4384 u42 42) u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1328,(R (R (R Z5248 u42 42) u102 102) u106 106),Z1328,Z1328⟩,⟨Z2406,Z6106,Z2406,Z2406⟩,⟨(R Z3209 u125 125),(R (R Z7443 u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u4 Z557 4),Z4600,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u95 (R Z1605 u91 91) 95),(R (R Z5379 u42 42) u106 106),(R u95 (R Z1605 u91 91) 95),(R u95 (R Z1605 u91 91) 95)⟩,⟨Z2663,(R Z6642 u111 111),Z2663,Z2663⟩,⟨Z3589,Z7759,Z3589,Z3589⟩⟩,⟨⟨(R u96 Z794 96),(R Z4975 u15 15),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u68 Z1863 68),(R Z5661 u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2763 53),(R Z6866 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4180 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1161,(R (R Z5136 u86 86) u102 102),Z1161,Z1161⟩,⟨Z2210,Z5802,Z2210,Z2210⟩,⟨(R u57 Z3000 57),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4489 u102 102),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u27 Z1398 27),(R (R Z5274 u42 42) u106 106),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2475 u64 64),Z6214,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3353,(R (R Z7488 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z595,Z4702,Z595,Z595⟩,⟨(R u65 Z1692 65),Z5412,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2698,Z6719,Z2698,Z2698⟩,⟨Z3670,(R (R Z7814 u64 64) u128 128),Z3670,Z3670⟩⟩,⟨⟨Z892,(R Z5009 u15 15),Z892,Z892⟩,⟨Z1942,(R Z5692 u102 102),Z1942,Z1942⟩,⟨(R u117 Z2834 117),Z6940,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4237,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1215,(R Z5164 u86 86),Z1215,Z1215⟩,⟨Z2249,Z5856,Z2249,Z2249⟩,⟨Z3052,(R Z7254 u111 111),Z3052,Z3052⟩⟩,⟨⟨(R u1 Z389 1),Z4544,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 Z1474 95),Z5311,(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6318,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3430,Z7590,Z3430,Z3430⟩⟩,⟨⟨(R u14 Z661 14),(R (R Z4912 u15 15) u86 86),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1782,Z5535,Z1782,Z1782⟩,⟨Z2718,(R (R Z6763 u64 64) u128 128),Z2718,Z2718⟩,⟨Z3732,(R (R (R Z7850 u64 64) u111 111) u128 128),Z3732,Z3732⟩⟩,⟨⟨(R Z968 u91 91),(R Z5027 u15 15),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2007,(R (R Z5713 u42 42) u106 106),Z2007,Z2007⟩,⟨Z2891,(R (R Z7015 u64 64) u128 128),Z2891,Z2891⟩,(R (R Z4052 u15 15) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4102 u15 15),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),(R Z5066 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2061,(R (R Z5756 u42 42) u106 106),Z2061,Z2061⟩,⟨(R u57 Z2927 57),Z7072,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4297,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1302,Z5206,Z1302,Z1302⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z6002,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3158,(R (R Z7391 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z523,(R (R Z4578 u42 42) u106 106),Z523,Z523⟩,⟨Z1533,(R (R Z5363 u42 42) u106 106),Z1533,Z1533⟩,⟨Z2613,Z6466,Z2613,Z2613⟩,⟨Z3563,(R (R Z7726 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨(R u95 Z739 95),(R Z4943 u15 15),(R u95 Z739 95),(R u95 Z739 95)⟩,⟨(R u4 Z1834 4),Z5576,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4145 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1098,(R Z5108 u86 86),Z1098,Z1098⟩,⟨(R u121 Z2123 121),(R (R Z5780 u42 42) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2950 57),Z7131,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z328,Z4402,Z328,Z328⟩,⟨Z1335,(R Z5256 u102 102),Z1335,Z1335⟩,⟨(R (R Z2423 u15 15) u45 45),Z6126,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨(R (R Z3234 u31 31) u64 64),Z7461,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4620,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z5388,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2668,Z6666,Z2668,Z2668⟩,⟨Z3595,(R (R Z7765 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨Z811,(R (R Z4991 u15 15) u102 102),Z811,Z811⟩,⟨(R Z1893 u45 45),(R (R (R Z5666 u42 42) u102 102) u106 106),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2806,(R (R Z6877 u64 64) u128 128),Z2806,Z2806⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4186 u86 86),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u95 Z1172 95),(R (R (R Z5148 u42 42) u86 86) u106 106),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨Z2224,Z5812,Z2224,Z2224⟩,⟨(R u57 Z3010 57),Z7195,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4508 u102 102),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1432 96),Z5283,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2491,Z6234,Z2491,Z2491⟩,⟨Z3382,(R (R Z7500 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u109 Z641 109),Z4714,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1706,Z5417,Z1706,Z1706⟩,⟨Z2703,Z6733,Z2703,Z2703⟩,⟨Z3675,(R Z7824 u111 111),Z3675,Z3675⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R Z5014 u15 15) u42 42) u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1948,(R Z5696 u102 102),Z1948,Z1948⟩,⟨(R u117 Z2844 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4252,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1226 96),(R Z5182 u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2267,Z5861,Z2267,Z2267⟩,⟨(R Z3075 u64 64),(R (R (R Z7291 u64 64) u111 111) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4553 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 Z1485 95),(R (R Z5330 u42 42) u106 106),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2560,Z6334,Z2560,Z2560⟩,⟨Z3472,(R (R Z7629 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z4918 u15 15) u86 86),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1802,(R (R Z5544 u42 42) u106 106),Z1802,Z1802⟩,⟨(R u53 Z2725 53),Z6769,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3758⟩,⟨⟨(R u4 Z976 4),(R Z5038 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2022,Z5722,Z2022,Z2022⟩,⟨Z2898,(R (R Z7033 u64 64) u128 128),Z2898,Z2898⟩,(R Z4058 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4116 u15 15),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R Z5074 u86 86),Z1023,Z1023⟩,⟨Z2066,(R (R Z5760 u42 42) u106 106),Z2066,Z2066⟩,⟨(R u121 Z2933 121),(R Z7079 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z228,Z4309,Z228,Z228⟩,⟨Z1313,(R (R Z5225 u42 42) u106 106),Z1313,Z1313⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R Z6026 u64 64) u128 128),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨(R Z3182 u64 64),(R (R Z7397 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z541,(R (R Z4582 u42 42) u106 106),Z541,Z541⟩,⟨(R u96 (R u95 Z1582 95) 96),Z5370,(R u96 (R u95 Z1582 95) 96),(R u96 (R u95 Z1582 95) 96)⟩,⟨Z2639,Z6494,Z2639,Z2639⟩,⟨Z3574,Z7742,Z3574,Z3574⟩⟩,⟨⟨(R u95 Z748 95),(R Z4950 u15 15),(R u95 Z748 95),(R u95 Z748 95)⟩,⟨(R u68 Z1848 68),Z5585,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2755 53),Z6833,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4152 u42 42) u86 86) u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1129,(R Z5114 u86 86),Z1129,Z1129⟩,⟨Z2189,(R (R Z5784 u42 42) u106 106),Z2189,Z2189⟩,⟨(R u121 Z2973 121),Z7145,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z333,Z4413,Z333,Z333⟩,⟨Z1339,Z5263,Z1339,Z1339⟩,⟨Z2458,Z6170,Z2458,Z2458⟩,⟨Z3319,(R Z7471 u111 111),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z580 68),Z4674,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1644 96),Z5402,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2677,(R Z6678 u111 111),Z2677,Z2677⟩,⟨Z3633,Z7797,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4997 u15 15) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R (R Z5670 u42 42) u102 102) u106 106),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2810 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4197,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1185,(R (R (R Z5153 u42 42) u86 86) u106 106),Z1185,Z1185⟩,⟨(R Z2236 u111 111),Z5838,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7237 u64 64) u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4514 u42 42) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1438 96),Z5296,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2501 u111 111) u128 128),Z6254,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3413,(R (R Z7545 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u14 Z653 14),Z4724,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R Z1736 u42 42),(R Z5525 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2707,Z6740,Z2707,Z2707⟩,⟨Z3684,Z7835,Z3684,Z3684⟩⟩,⟨⟨Z917,(R (R (R Z5018 u15 15) u42 42) u106 106),Z917,Z917⟩,⟨Z1982,(R Z5704 u102 102),Z1982,Z1982⟩,⟨Z2857,(R (R Z6991 u64 64) u128 128),Z2857,Z2857⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4266 u102 102),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5188 u86 86),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2276,Z5866,Z2276,Z2276⟩,⟨Z3093,Z7303,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4561 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1505,Z5338,Z1505,Z1505⟩,⟨Z2583,Z6350,Z2583,Z2583⟩,⟨Z3530,(R (R Z7642 u64 64) u128 128),Z3530,Z3530⟩⟩,⟨⟨(R u14 Z669 14),(R Z4923 u15 15),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1813,(R (R Z5548 u42 42) u106 106),Z1813,Z1813⟩,⟨(R u53 Z2732 53),Z6777,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3775⟩,⟨⟨(R u4 Z984 4),(R Z5044 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2027 u111 111),Z5733,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2907 u128 128),Z7042,(R Z2907 u128 128),(R Z2907 u128 128)⟩,(R (R Z4076 u15 15) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4084 u15 15) u42 42) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z999 68),(R Z5054 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2033,Z5748,Z2033,Z2033⟩,⟨(R u57 Z2914 57),Z7058,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4275 u42 42) u106 106),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u121 Z1271 121),Z5194,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2290 u106 106),Z5958,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3101 u128 128),Z7349,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4567 u42 42) u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u14 Z1510 14),(R Z5356 u102 102),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2600,(R (R Z6398 u64 64) u128 128),Z2600,Z2600⟩,⟨Z3538,(R (R Z7677 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨(R u14 Z677 14),(R Z4930 u15 15),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1818,Z5556,Z1818,Z1818⟩,⟨(R u117 Z2740 117),Z6788,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4126 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),(R Z5084 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2079 u102 102),(R (R Z5773 u42 42) u106 106),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2942 121),(R (R Z7094 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R (R Z280 u78 78) u86 86) u102 102),Z4380,(R (R (R Z280 u78 78) u86 86) u102 102),(R (R (R Z280 u78 78) u86 86) u102 102)⟩,⟨Z1322,Z5233,Z1322,Z1322⟩,⟨(R u14 Z2368 14),Z6078,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7428,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4587 u42 42) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u95 Z1593 95),(R (R Z5376 u42 42) u106 106),(R u95 Z1593 95),(R u95 Z1593 95)⟩,⟨Z2659,(R (R Z6566 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3583,(R (R Z7753 u64 64) u128 128),Z3583,Z3583⟩⟩,⟨⟨Z791,(R Z4970 u15 15),Z791,Z791⟩,⟨(R u68 Z1859 68),(R Z5658 u102 102),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2760 53),(R Z6845 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4172 u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1156,(R (R Z5133 u86 86) u102 102),Z1156,Z1156⟩,⟨Z2198,Z5797,Z2198,Z2198⟩,⟨(R u121 Z2981 121),(R (R Z7166 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4473 u42 42) u102 102) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R u27 Z1367 27) u31 31),(R (R Z5271 u42 42) u106 106),(R (R u27 Z1367 27) u31 31),(R (R u27 Z1367 27) u31 31)⟩,⟨Z2467,Z6194,Z2467,Z2467⟩,⟨Z3341,(R Z7483 u111 111),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z589 68),Z4686,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u1 Z1663 1),Z5408,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2694,(R (R (R Z6706 u64 64) u111 111) u128 128),Z2694,Z2694⟩,⟨Z3645,Z7806,Z3645,Z3645⟩⟩,⟨⟨Z864,(R Z5005 u15 15),Z864,Z864⟩,⟨Z1935,(R Z5678 u102 102),Z1935,Z1935⟩,⟨(R u53 Z2821 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4214 u42 42) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1207 u32 32),(R Z5161 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2241 u111 111),Z5849,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z3036 121),Z7251,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4536,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1470 u31 31),Z5308,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2506 u128 128),Z6302,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3425,(R (R Z7577 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u14 Z658 14),(R (R (R Z4909 u15 15) u86 86) u102 102),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5531 u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2715,(R Z6745 u111 111),Z2715,Z2715⟩,⟨Z3725,(R (R Z7845 u64 64) u128 128),Z3725,Z3725⟩⟩,⟨⟨(R Z964 u91 91),(R Z5024 u15 15),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1998,(R (R Z5710 u42 42) u106 106),Z1998,Z1998⟩,⟨Z2882,Z7009,Z2882,Z2882⟩,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4097 u15 15),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),(R (R Z5061 u86 86) u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2052,Z5752,Z2052,Z2052⟩,⟨(R u57 Z2920 57),Z7066,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4290,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1288,Z5199,Z1288,Z1288⟩,⟨(R Z2294 u106 106),Z5974,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7361 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4573 u42 42) u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u14 Z1520 14),(R Z5360 u102 102),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2609,Z6442,Z2609,Z2609⟩,⟨Z3545,(R (R Z7687 u64 64) u128 128),Z3545,Z3545⟩⟩,⟨⟨(R u95 Z734 95),(R (R Z4940 u15 15) u102 102),(R u95 Z734 95),(R u95 Z734 95)⟩,⟨(R u4 Z1828 4),Z5570,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),Z6793,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4136 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,(R Z5104 u86 86),Z1088,Z1088⟩,⟨Z2083,(R (R Z5777 u42 42) u106 106),Z2083,Z2083⟩,⟨Z2946,Z7123,Z2946,Z2946⟩⟩,⟨⟨Z310,Z4393,Z310,Z310⟩,⟨Z1329,(R Z5249 u102 102),Z1329,Z1329⟩,⟨Z2407,Z6110,Z2407,Z2407⟩,⟨Z3211,Z7449,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z560 4),Z4604,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R Z5380 u42 42) u106 106),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2665,(R (R Z6650 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3591,(R Z7760 u111 111),Z3591,Z3591⟩⟩,⟨⟨(R u96 Z803 96),(R Z4976 u15 15),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1864 68),(R Z5662 u102 102),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2780 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4181 u86 86),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u95 Z1163 95),(R (R Z5137 u86 86) u102 102),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨Z2217,Z5805,Z2217,Z2217⟩,⟨(R u57 Z3001 57),(R (R Z7172 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4494 u102 102),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1409,(R (R Z5275 u42 42) u106 106),Z1409,Z1409⟩,⟨Z2476,Z6218,Z2476,Z2476⟩,⟨Z3355,Z7491,Z3355,Z3355⟩⟩,⟨⟨Z599,Z4704,Z599,Z599⟩,⟨(R u65 Z1694 65),Z5413,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2699,Z6725,Z2699,Z2699⟩,⟨Z3671,(R (R (R Z7816 u64 64) u111 111) u128 128),Z3671,Z3671⟩⟩,⟨⟨Z894,(R Z5010 u15 15),Z894,Z894⟩,⟨Z1945,(R Z5693 u102 102),Z1945,Z1945⟩,⟨(R u117 Z2835 117),(R Z6943 u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4247,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1216 96),(R Z5176 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2252,Z5858,Z2252,Z2252⟩,⟨Z3072,(R (R Z7256 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u1 Z398 1),Z4548,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 Z1476 95),Z5312,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6322,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3456,(R (R Z7596 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R u14 Z662 14),(R (R Z4914 u15 15) u86 86),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1787,Z5538,Z1787,Z1787⟩,⟨(R u53 Z2721 53),Z6764,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3753,(R (R Z7851 u64 64) u128 128),Z3753,Z3753⟩⟩,⟨⟨(R Z969 u91 91),(R Z5028 u15 15),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2009,(R (R Z5714 u42 42) u106 106),Z2009,Z2009⟩,⟨Z2892,(R (R Z7021 u64 64) u128 128),Z2892,Z2892⟩,(R Z4054 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4104 u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),(R Z5069 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2062,(R (R Z5757 u42 42) u106 106),Z2062,Z2062⟩,⟨(R u57 Z2929 57),Z7076,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4298,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1305,Z5207,Z1305,Z1305⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z6006,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨(R Z3179 u64 64),(R Z7392 u111 111),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z526,(R (R Z4579 u42 42) u106 106),Z526,Z526⟩,⟨(R u96 Z1539 96),Z5364,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2623,Z6470,Z2623,Z2623⟩,⟨Z3566,(R (R Z7729 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨Z742,(R Z4945 u15 15),Z742,Z742⟩,⟨(R u4 Z1836 4),Z5582,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6819,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4148 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1099,(R Z5111 u86 86),Z1099,Z1099⟩,⟨(R u121 Z2125 121),(R (R Z5781 u42 42) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),Z7133,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z329,Z4405,Z329,Z329⟩,⟨Z1336,(R Z5257 u102 102),Z1336,Z1336⟩,⟨Z2454,Z6130,Z2454,Z2454⟩,⟨(R (R Z3235 u31 31) u64 64),Z7462,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4649,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z5389,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2669,(R (R Z6669 u64 64) u128 128),Z2669,Z2669⟩,⟨Z3596,(R Z7766 u111 111),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z4992 u15 15) u42 42) u102 102) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1909 117),(R (R (R Z5667 u42 42) u102 102) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2807 53),(R Z6878 u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4188 u86 86),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1178,(R (R (R Z5150 u42 42) u86 86) u106 106),Z1178,Z1178⟩,⟨Z2225,Z5814,Z2225,Z2225⟩,⟨(R u57 Z3011 57),Z7196,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4509 u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1433 96),Z5292,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2493,Z6242,Z2493,Z2493⟩,⟨Z3385,(R (R Z7511 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u109 Z644 109),Z4717,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1712,(R Z5521 u102 102),Z1712,Z1712⟩,⟨Z2704,Z6736,Z2704,Z2704⟩,⟨Z3677,(R (R Z7829 u64 64) u128 128),Z3677,Z3677⟩⟩,⟨⟨Z914,(R (R (R Z5015 u15 15) u42 42) u106 106),Z914,Z914⟩,⟨Z1949,(R Z5699 u102 102),Z1949,Z1949⟩,⟨(R u117 Z2845 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4258,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1228 96),(R Z5184 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2273,Z5862,Z2273,Z2273⟩,⟨Z3086,(R (R Z7292 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4554 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 Z1487 95),Z5331,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2576,(R Z6338 u111 111),Z2576,Z2576⟩,⟨Z3488,(R (R (R Z7631 u64 64) u111 111) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z4919 u15 15) u86 86),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1803,(R (R Z5545 u42 42) u106 106),Z1803,Z1803⟩,⟨(R u53 Z2726 53),Z6774,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3759⟩,⟨⟨(R u4 Z978 4),(R Z5040 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2024 u111 111),Z5723,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2901,(R (R (R Z7035 u64 64) u111 111) u128 128),Z2901,Z2901⟩,(R Z4060 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4117 u15 15),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1027 53),(R (R Z5076 u86 86) u102 102),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2073,(R (R Z5768 u42 42) u106 106),Z2073,Z2073⟩,⟨(R u121 Z2934 121),(R (R Z7081 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u14 Z243 14),Z4310,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1315,Z5226,Z1315,Z1315⟩,⟨Z2348,Z6042,Z2348,Z2348⟩,⟨Z3183,Z7398,Z3183,Z3183⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4583 u42 42) u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 (R u95 Z1583 95) 96),Z5371,(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2645,Z6514,Z2645,Z2645⟩,⟨Z3575,(R (R Z7747 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨(R Z753 u111 111),(R Z4951 u15 15),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u68 Z1851 68),Z5586,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2756 53),Z6834,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4161 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1132,(R (R Z5127 u86 86) u102 102),Z1132,Z1132⟩,⟨Z2190,(R (R Z5785 u42 42) u106 106),Z2190,Z2190⟩,⟨(R u121 Z2974 121),(R (R Z7151 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z334,Z4414,Z334,Z334⟩,⟨Z1340,Z5266,Z1340,Z1340⟩,⟨Z2459,Z6174,Z2459,Z2459⟩,⟨Z3331,(R (R Z7473 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z581 68),Z4677,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1646 96),Z5403,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2681,Z6682,Z2681,Z2681⟩,⟨Z3635,(R Z7800 u111 111),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4998 u15 15) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R (R Z5671 u42 42) u102 102) u106 106),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2817 53),(R Z6898 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4198,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1186,(R (R (R Z5154 u42 42) u86 86) u106 106),Z1186,Z1186⟩,⟨(R Z2237 u111 111),Z5839,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7242,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4516 u42 42) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1439 96),Z5297,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2502 u111 111),Z6270,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3417,(R (R Z7556 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u14 Z654 14),Z4732,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5526 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2709,Z6741,Z2709,Z2709⟩,⟨Z3689,(R (R Z7836 u64 64) u128 128),Z3689,Z3689⟩⟩,⟨⟨(R u27 Z926 27),(R (R (R Z5019 u15 15) u42 42) u106 106),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1984,(R Z5705 u102 102),Z1984,Z1984⟩,⟨Z2859,Z6994,Z2859,Z2859⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4268 u102 102),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1242 57),(R Z5189 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2278,Z5867,Z2278,Z2278⟩,⟨Z3094,(R Z7304 u111 111),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4562 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u14 Z1506 14),Z5339,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2585,Z6354,Z2585,Z2585⟩,⟨Z3531,(R Z7649 u111 111),Z3531,Z3531⟩⟩,⟨⟨(R u14 Z670 14),(R (R Z4925 u15 15) u102 102),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1814,(R (R Z5549 u42 42) u106 106),Z1814,Z1814⟩,⟨(R u53 Z2735 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3776⟩,⟨⟨(R u4 Z986 4),(R Z5046 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2028 u111 111),Z5734,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2908,Z7046,Z2908,Z2908⟩,(R Z4077 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4085 u15 15),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1002 68),(R Z5055 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2038,Z5749,Z2038,Z2038⟩,⟨(R u57 Z2916 57),Z7063,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4276 u42 42) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1279 121),(R Z5196 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2291 u106 106),Z5962,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3102,(R (R Z7352 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4569 u42 42) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u14 Z1517 14),(R Z5357 u102 102),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2602,Z6410,Z2602,Z2602⟩,⟨Z3539,(R (R Z7681 u64 64) u128 128),Z3539,Z3539⟩⟩,⟨⟨(R u14 Z678 14),(R Z4932 u15 15),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u4 Z1822 4),Z5557,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),Z6789,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4128 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1070 u86 86),(R Z5086 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2080 u102 102),(R (R Z5774 u42 42) u106 106),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z2943 121),Z7100,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z281,(R (R Z4381 u42 42) u106 106),Z281,Z281⟩,⟨Z1325,Z5234,Z1325,Z1325⟩,⟨(R u109 Z2377 109),Z6082,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7433 u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4588 u42 42) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u95 Z1595 95),(R (R Z5377 u42 42) u106 106),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨Z2660,(R (R Z6626 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3585,(R Z7756 u111 111),Z3585,Z3585⟩⟩,⟨⟨(R u96 Z792 96),(R Z4972 u15 15),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u68 Z1860 68),(R Z5659 u102 102),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2761 53),(R (R Z6847 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4173 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1158,(R (R Z5134 u86 86) u102 102),Z1158,Z1158⟩,⟨Z2204,Z5798,Z2204,Z2204⟩,⟨(R Z2998 u106 106),(R Z7167 u111 111),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4474 u42 42) u102 102) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1394,(R (R Z5272 u42 42) u106 106),Z1394,Z1394⟩,⟨Z2469,Z6206,Z2469,Z2469⟩,⟨Z3351,(R (R Z7485 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z590 68),Z4689,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u1 Z1672 1),Z5409,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2696,(R (R Z6710 u64 64) u128 128),Z2696,Z2696⟩,⟨Z3647,(R (R Z7807 u64 64) u128 128),Z3647,Z3647⟩⟩,⟨⟨Z882,(R Z5006 u15 15),Z882,Z882⟩,⟨Z1937,(R Z5679 u102 102),Z1937,Z1937⟩,⟨(R u53 Z2822 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4216 u42 42) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1208 u32 32),(R Z5162 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2242,Z5852,Z2242,Z2242⟩,⟨(R u121 Z3037 121),Z7252,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z384,Z4538,Z384,Z384⟩,⟨Z1472,Z5309,Z1472,Z1472⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6306,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3427,Z7586,Z3427,Z3427⟩⟩,⟨⟨(R u14 Z659 14),(R (R Z4910 u15 15) u86 86),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1765,(R (R Z5532 u42 42) u106 106),Z1765,Z1765⟩,⟨Z2716,Z6746,Z2716,Z2716⟩,⟨Z3727,(R (R (R Z7847 u64 64) u111 111) u128 128),Z3727,Z3727⟩⟩,⟨⟨Z966,(R Z5025 u15 15),Z966,Z966⟩,⟨Z2001,(R (R Z5711 u42 42) u106 106),Z2001,Z2001⟩,⟨(R Z2883 u64 64),Z7010,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4098 u15 15),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5063 u42 42) u86 86) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2055,(R (R Z5754 u42 42) u106 106),Z2055,Z2055⟩,⟨(R u57 Z2922 57),(R (R Z7067 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4291,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1299,Z5202,Z1299,Z1299⟩,⟨(R u109 Z2328 109),Z5978,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7382 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z493,(R (R Z4574 u42 42) u106 106),Z493,Z493⟩,⟨(R u96 Z1527 96),(R Z5361 u102 102),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2610,(R (R Z6446 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3548,(R (R Z7696 u64 64) u128 128),Z3548,Z3548⟩⟩,⟨⟨Z736,(R Z4941 u15 15),Z736,Z736⟩,⟨(R u4 Z1831 4),Z5571,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),Z6796,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4141 u86 86) u102 102),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1090,(R (R (R Z5105 u42 42) u86 86) u106 106),Z1090,Z1090⟩,⟨(R u57 Z2099 57),(R (R Z5778 u42 42) u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2947 57),Z7124,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z316,Z4397,Z316,Z316⟩,⟨Z1330,(R Z5251 u102 102),Z1330,Z1330⟩,⟨Z2409,Z6114,Z2409,Z2409⟩,⟨(R Z3232 u64 64),(R Z7450 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4612,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z5381 u42 42) u106 106),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2666,Z6654,Z2666,Z2666⟩,⟨Z3593,(R (R Z7762 u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨(R u96 Z804 96),(R Z4977 u15 15),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1871,(R (R (R Z5663 u42 42) u102 102) u106 106),Z1871,Z1871⟩,⟨(R u117 Z2781 117),(R Z6871 u111 111),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4184 u86 86),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u95 Z1166 95),(R (R (R Z5138 u42 42) u86 86) u106 106),(R u95 Z1166 95),(R u95 Z1166 95)⟩,⟨Z2219,Z5808,Z2219,Z2219⟩,⟨(R u57 Z3002 57),Z7181,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4497 u102 102),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1420 u32 32),(R (R Z5276 u42 42) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2478 u64 64),(R Z6222 u111 111),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3357,Z7494,Z3357,Z3357⟩⟩,⟨⟨(R u109 Z638 109),Z4708,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u65 Z1698 65),Z5414,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2700,(R Z6728 u111 111),Z2700,Z2700⟩,⟨Z3672,(R (R Z7817 u64 64) u128 128),Z3672,Z3672⟩⟩,⟨⟨Z899,(R Z5011 u15 15),Z899,Z899⟩,⟨Z1946,(R Z5694 u102 102),Z1946,Z1946⟩,⟨(R u117 Z2836 117),(R (R Z6945 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4248,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1217 96),(R Z5177 u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2264 u42 42),Z5859,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3073 u64 64),(R (R Z7282 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4549,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1479,(R Z5328 u102 102),Z1479,Z1479⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6326,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3469,(R (R Z7622 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4915 u15 15) u86 86),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1789,Z5540,Z1789,Z1789⟩,⟨(R u53 Z2722 53),Z6767,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3754,(R (R (R Z7852 u64 64) u111 111) u128 128),Z3754,Z3754⟩⟩,⟨⟨Z970,(R Z5036 u15 15),Z970,Z970⟩,⟨Z2010,(R (R Z5715 u42 42) u106 106),Z2010,Z2010⟩,⟨Z2895,(R (R Z7026 u64 64) u128 128),Z2895,Z2895⟩,(R Z4056 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4105 u15 15),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),(R Z5071 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2064,(R (R Z5758 u42 42) u106 106),Z2064,Z2064⟩,⟨(R u121 Z2930 121),Z7077,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4306,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1310,(R Z5223 u102 102),Z1310,Z1310⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z6018 u111 111),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨(R Z3180 u64 64),(R (R Z7394 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z532,(R (R Z4580 u42 42) u106 106),Z532,Z532⟩,⟨(R (R Z1551 u78 78) u86 86),Z5368,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2634,Z6474,Z2634,Z2634⟩,⟨Z3568,(R (R (R Z7731 u64 64) u111 111) u128 128),Z3568,Z3568⟩⟩,⟨⟨(R u95 Z743 95),(R Z4948 u15 15),(R u95 Z743 95),(R u95 Z743 95)⟩,⟨(R u4 Z1837 4),Z5583,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,Z6823,Z2753,Z2753⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4149 u42 42) u86 86) u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1100,(R Z5112 u86 86),Z1100,Z1100⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5782 u42 42) u106 106),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2953 57),(R Z7134 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z330,Z4410,Z330,Z330⟩,⟨Z1337,(R (R Z5258 u42 42) u106 106),Z1337,Z1337⟩,⟨Z2455,(R Z6158 u111 111),Z2455,Z2455⟩,⟨(R Z3237 u31 31),(R (R Z7467 u64 64) u128 128),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u68 Z574 68),Z4660,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5397,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2670,(R (R Z6670 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3613,(R (R (R Z7767 u64 64) u111 111) u128 128),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4993 u15 15) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R (R Z5668 u42 42) u102 102) u106 106),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2808 53),(R (R Z6880 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4189,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1182,(R (R (R Z5151 u42 42) u86 86) u106 106),Z1182,Z1182⟩,⟨Z2230,Z5815,Z2230,Z2230⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7201 u64 64) u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4510 u102 102),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1435,Z5293,Z1435,Z1435⟩,⟨Z2495,Z6246,Z2495,Z2495⟩,⟨Z3386,(R (R Z7521 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨(R u109 Z645 109),Z4720,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1724,(R (R (R Z5522 u42 42) u102 102) u106 106),Z1724,Z1724⟩,⟨Z2705,Z6737,Z2705,Z2705⟩,⟨Z3682,(R (R (R Z7831 u64 64) u111 111) u128 128),Z3682,Z3682⟩⟩,⟨⟨(R Z915 u86 86),(R (R (R Z5016 u15 15) u42 42) u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1950,(R Z5700 u102 102),Z1950,Z1950⟩,⟨(R u117 Z2846 117),Z6976,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4260,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1231 u86 86),(R Z5185 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2274,Z5864,Z2274,Z2274⟩,⟨Z3088,Z7297,Z3088,Z3088⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4555 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1498 u125 125),Z5334,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2581,Z6342,Z2581,Z2581⟩,⟨Z3489,(R (R Z7632 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u14 Z667 14),(R (R Z4920 u15 15) u86 86),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1805,(R (R Z5546 u42 42) u106 106),Z1805,Z1805⟩,⟨(R u53 Z2728 53),Z6775,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3762⟩,⟨⟨(R u4 Z980 4),(R Z5041 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2025 u111 111),Z5724,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2904,(R (R Z7036 u64 64) u128 128),Z2904,Z2904⟩,(R Z4066 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4122 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),(R Z5077 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2076,(R (R Z5770 u42 42) u106 106),Z2076,Z2076⟩,⟨(R u121 Z2936 121),Z7082,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u14 Z248 14),Z4312,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1316,Z5228,Z1316,Z1316⟩,⟨Z2362,Z6054,Z2362,Z2362⟩,⟨Z3203,Z7401,Z3203,Z3203⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4584 u42 42) u106 106),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u96 (R u95 Z1587 95) 96),Z5372,(R u96 (R u95 Z1587 95) 96),(R u96 (R u95 Z1587 95) 96)⟩,⟨Z2647,(R (R Z6530 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3577,Z7748,Z3577,Z3577⟩⟩,⟨⟨Z758,(R (R Z4967 u15 15) u102 102),Z758,Z758⟩,⟨(R u68 Z1853 68),(R (R (R Z5653 u42 42) u102 102) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2757 53),Z6835,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4165 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1135,(R (R (R (R Z5128 u42 42) u86 86) u102 102) u106 106),Z1135,Z1135⟩,⟨Z2193,(R (R Z5786 u42 42) u106 106),Z2193,Z2193⟩,⟨(R u121 Z2976 121),(R Z7155 u111 111),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4416,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u27 Z1349 27),Z5267,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2461,Z6178,Z2461,Z2461⟩,⟨Z3335,(R Z7476 u111 111),Z3335,Z3335⟩⟩,⟨⟨(R u68 Z583 68),Z4678,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1649 96),Z5404,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2684,(R (R Z6686 u64 64) u128 128),Z2684,Z2684⟩,⟨Z3637,(R (R Z7802 u64 64) u128 128),Z3637,Z3637⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5000 u15 15) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,(R Z5673 u102 102),Z1925,Z1925⟩,⟨(R u53 Z2818 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3863⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4205 u102 102),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1195,(R (R (R Z5155 u42 42) u86 86) u106 106),Z1195,Z1195⟩,⟨(R Z2238 u111 111),Z5842,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z3026 121),Z7243,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4520,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1444 u91 91),Z5302,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z6290 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3420,(R (R Z7563 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u14 Z655 14),(R (R Z4904 u15 15) u86 86),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R Z1761 u102 102),(R Z5528 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2710,Z6742,Z2710,Z2710⟩,⟨Z3691,(R (R Z7839 u64 64) u128 128),Z3691,Z3691⟩⟩,⟨⟨(R u27 Z935 27),(R (R (R Z5020 u15 15) u42 42) u106 106),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1986,(R Z5706 u102 102),Z1986,Z1986⟩,⟨Z2878,Z6995,Z2878,Z2878⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4270,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5190 u86 86),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2285,Z5868,Z2285,Z2285⟩,⟨Z3098,(R (R Z7306 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4563 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1507,(R Z5352 u102 102),Z1507,Z1507⟩,⟨Z2597,Z6358,Z2597,Z2597⟩,⟨Z3533,(R (R Z7651 u64 64) u128 128),Z3533,Z3533⟩⟩,⟨⟨(R u14 Z671 14),(R Z4926 u15 15),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1815,(R (R Z5550 u42 42) u106 106),Z1815,Z1815⟩,⟨(R u53 Z2736 53),Z6781,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3778⟩,⟨⟨(R u4 Z987 4),(R Z5048 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2029 u111 111),Z5736,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2909 u128 128),(R (R Z7052 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩,(R Z4080 u15 15)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27932 ok27932)
