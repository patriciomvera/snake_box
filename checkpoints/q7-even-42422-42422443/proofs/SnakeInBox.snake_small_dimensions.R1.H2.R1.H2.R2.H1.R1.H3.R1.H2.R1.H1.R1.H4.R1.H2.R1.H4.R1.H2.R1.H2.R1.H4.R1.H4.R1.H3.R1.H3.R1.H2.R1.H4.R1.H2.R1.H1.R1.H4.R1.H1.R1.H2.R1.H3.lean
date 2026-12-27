import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s34032 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 999920076306759742) (lf 90117)) (node (lf 88255274378863047984037892) (lf 918828890037256236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047159881) (lf 124809334849548) (lf 7047159881) (lf 7047159881)) (node (lf 1108012517094375590) (lf 720654009731645454) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1384583) (lf 94561624227845) (lf 1384583) (lf 1384583)) (node (lf 33538124849165) (lf 8412724202890844700724) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712209) (lf 84669039607834) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 7969714098252183502870) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 139646903238710) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286613) (lf 8855355991966666555450) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571270) (lf 124809335144496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693419988264484920) (lf 999920073890840602) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 120409073868939) (lf 123153356161031) (lf 120409073868939) (lf 120409073868939)) (node (lf 1564735) (lf 8486511197877514797142) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1130525566220091472) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 6789194543922755797030) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335429) (lf 3506533) (lf 1044957174105440350) (lf 1335429)) (node (lf 30239321546787) (lf 8486511174787770613804) (lf 30239321546787) (lf 30239321546787)) (node (lf 13758980291) (lf 1022431474152505358) (lf 13758980291) (lf 13758980291)) (node (lf 108807751456828358694338600) (lf 8191327224318187470862) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2885787659) (lf 94566926450732) (lf 2885787659) (lf 2885787659)) (node (lf 12819243175) (lf 963872580610506806) (lf 12819243175) (lf 12819243175)) (node (lf 15101206673) (lf 1022418281220735008) (lf 15101206673) (lf 15101206673)) (node (lf 16175145137) (lf 828744798835245078) (lf 16175145137) (lf 16175145137))) (node (node (lf 1220629) (lf 1144016568860000314) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 8412724206189379584058) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709622509721) (lf 1130525564609478712) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783967) (lf 7674674284960909033504) (lf 17114783967) (lf 17114783967))) (node (node (lf 120957017686156) (lf 1144039658604183652) (lf 120957017686156) (lf 120957017686156)) (node (lf 12416589985) (lf 1008926171352268890) (lf 12416589985) (lf 12416589985)) (node (lf 123709890961617) (lf 666609714691473420) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227961) (lf 120958090706992) (lf 3227961) (lf 3227961)))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 3825606697) (lf 963869282075590708) (lf 3825606697) (lf 3825606697)) (node (lf 121509793849541) (lf 1022435872601735188) (lf 121509793849541) (lf 121509793849541)) (node (lf 892971) (lf 990882087907393556) (lf 892971) (lf 892971))) (node (node (lf 13758472331) (lf 1026919677798285319) (lf 13758472331) (lf 13758472331)) (node (lf 1369155862660448272) (lf 981902372551442486) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 14430134467) (lf 1130525562998865952) (lf 14430134467) (lf 14430134467)) (node (lf 2056439) (lf 8191210135125922136086) (lf 2056439) (lf 2056439))) (node (node (lf 117657878806662) (lf 1026938371845161046) (lf 117657878806662) (lf 117657878806662)) (node (lf 93696104730988573316399126) (lf 8265105227498765598796) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610245066907) (lf 122052435230780) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 990899680899006496) (lf 3178761) (lf 3178761))) (node (node (lf 6375858203) (lf 6862999537914772619308) (lf 6375858203) (lf 6375858203)) (node (lf 6778626117) (lf 1035951067651424352) (lf 6778626117) (lf 6778626117)) (node (lf 1876195) (lf 8191147079233580695564) (lf 1876195) (lf 1876195)) (node (lf 3227973) (lf 990896383974686776) (lf 3227973) (lf 3227973)))) (node (node (node (lf 204807) (lf 3391869) (lf 204807) (lf 204807)) (node (lf 1417387) (lf 8043699249423435006004) (lf 1417387) (lf 1417387)) (node (lf 8707854107422429315212) (lf 1022425977131155478) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1663147) (lf 5903651740395191353366) (lf 1663147) (lf 1663147))) (node (node (lf 5435957261) (lf 112155286749189) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 123153356161078) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 91266109374502) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 7010483408616565243930) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416393365) (lf 1035947767908483077) (lf 12416393365) (lf 12416393365)) (node (lf 11584834534455804051482) (lf 8486529206778466173004) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 69825498701911) (lf 1022431477776384068) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277077) (lf 7674674287159932289060) (lf 3277077) (lf 3277077))) (node (node (lf 3422855203) (lf 1035922479140749356) (lf 3422855203) (lf 3422855203)) (node (lf 14430052551) (lf 1022395190134030348) (lf 14430052551) (lf 14430052551)) (node (lf 9003074085041039229124) (lf 5682272792713718054926) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375445) (lf 120959567183932) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155655) (lf 3539291) (lf 7969930297422576746566) (lf 155655)) (node (lf 125905692565667) (lf 8412679162496524402732) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012103) (lf 1022398488803180558) (lf 15638012103) (lf 15638012103)) (node (lf 57731273498697) (lf 8191075022739054264334) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1384581) (lf 837764092583575559) (lf 1384581) (lf 1384581)) (node (lf 90673421238057828838834188) (lf 9371954894725486215220) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843418129) (lf 1022425977399590938) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523751535) (lf 738672806287671318) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812127763) (lf 918836583665713159) (lf 1812127763) (lf 1812127763)) (node (lf 11363464596172608782356) (lf 8265105217603160948794) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 9076798002144061472918) (lf 101161714024504) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056411) (lf 7010501426313609642016) (lf 2056411) (lf 2056411))) (node (node (lf 14832378011) (lf 1144037459715145824) (lf 14832378011) (lf 14832378011)) (node (lf 8523341879) (lf 8486529212276024311894) (lf 8523341879) (lf 8523341879)) (node (lf 53332287299617) (lf 138003475005528) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457325) (lf 8560118003799113007142) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597575) (lf 3178857) (lf 1597575) (lf 1597575)) (node (lf 11342766243) (lf 8486529189186280128556) (lf 11342766243) (lf 11342766243)) (node (lf 1794251) (lf 1044959917650018318) (lf 1794251) (lf 1794251)) (node (lf 132506789404873) (lf 7969669061156398088212) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403045515) (lf 98964972421172) (lf 10403045515) (lf 10403045515)) (node (lf 11476983951) (lf 1035930175722176566) (lf 11476983951) (lf 11476983951)) (node (lf 123709085556881) (lf 1022421579755667488) (lf 123709085556881) (lf 123709085556881)) (node (lf 974947) (lf 8191183113528157863958) (lf 974947) (lf 974947))) (node (node (lf 12147925139) (lf 981896874993221639) (lf 12147925139) (lf 12147925139)) (node (lf 31339772796951) (lf 9371954898024021098554) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311374549144) (lf 107758783856700) (lf 119311374549144) (lf 119311374549144)) (node (lf 2089201) (lf 882793492458733600) (lf 2089201) (lf 2089201))) (node (node (lf 6375612443) (lf 126451891093509) (lf 6375612443) (lf 6375612443)) (node (lf 104465954111648) (lf 1026940569861783642) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709890896033) (lf 720652910220017676) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391803) (lf 7969930285327948841008) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1613957) (lf 3506547) (lf 1613957) (lf 1613957)) (node (lf 11879653543) (lf 1080962874132054068) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323589) (lf 1044959918052671508) (lf 130306155323589) (lf 130306155323589)) (node (lf 811083) (lf 7674674278363839266836) (lf 811083) (lf 811083))) (node (node (lf 7527046280383705464964) (lf 1035926877187244039) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450153) (lf 1080981565829988406) (lf 1450153) (lf 1450153)) (node (lf 981902380672499858) (lf 1022418281489170468) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056419) (lf 7674737329858134196246) (lf 2056419) (lf 2056419))) (node (node (lf 3825410071) (lf 1080981567239487574) (lf 3825410071) (lf 3825410071)) (node (lf 66524279136297) (lf 963882478497087564) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029609626) (lf 127558583386172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 8191327234213792120864) (lf 3293449) (lf 3293449))) (node (node (lf 6375858191) (lf 8264952087519248678956) (lf 6375858191) (lf 6375858191)) (node (lf 125907840311491) (lf 1144037459111116896) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 999876089398919180) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 8191291218610912624696) (lf 3211591) (lf 3211591)))) (node (node (node (lf 204805) (lf 3506557) (lf 204805) (lf 204805)) (node (lf 1400995) (lf 918833288083767348) (lf 1400995) (lf 1400995)) (node (lf 14027415695) (lf 1022435872735952918) (lf 14027415695) (lf 14027415695)) (node (lf 925805) (lf 7674539171474529533974) (lf 925805) (lf 925805))) (node (node (lf 9731956877) (lf 119855693643830) (lf 9731956877) (lf 9731956877)) (node (lf 92484965266054652776169490) (lf 125352379449398) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 103367511405016791359471638) (lf 1022431475763118118) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986798679) (lf 8191075029336124031002) (lf 7986798679) (lf 7986798679))) (node (node (lf 14564139161) (lf 1080983766396960858) (lf 14564139161) (lf 14564139161)) (node (lf 105015911211163) (lf 8855473095452583051340) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087639) (lf 1044959921273897028) (lf 6376087639) (lf 6376087639)) (node (lf 3211543) (lf 855774093315112996) (lf 3211543) (lf 3211543))) (node (node (lf 11476967587) (lf 7527109346167288709164) (lf 11476967587) (lf 11476967587)) (node (lf 15503909063) (lf 1022405085738827788) (lf 15503909063) (lf 15503909063)) (node (lf 9003074083391570215076) (lf 675618013457858574) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359063) (lf 999913472794427452) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286731) (lf 3440993) (lf 999920076843630662) (lf 286731)) (node (lf 125906229469349) (lf 9371909854331165917228) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564335817) (lf 1022407284896333838) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642341) (lf 8191183109130111352846) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1646737) (lf 1008900883457245228) (lf 1646737) (lf 1646737)) (node (lf 792728653582860428) (lf 9371972909123995729972) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396716473473078755344) (lf 1130522264061280282) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129856716849) (lf 747680005542428694) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013707411) (lf 1026922978548154426) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 963872582892437562) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120901719) (lf 1022424879901212728) (lf 8120901719) (lf 8120901719)) (node (lf 3113020) (lf 792721499374354464) (lf 3113020) (lf 3113020))) (node (node (lf 10805747853) (lf 1035953267681312868) (lf 10805747853) (lf 10805747853)) (node (lf 2089151) (lf 8855473100950141190230) (lf 2089151) (lf 2089151)) (node (lf 123710025212121) (lf 1044959922616074328) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309873) (lf 1044926379994873894) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 3309929) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 8855473077860397006892) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 1022413882368851988) (lf 1679437) (lf 1679437)) (node (lf 1080992019110461608) (lf 720657308266528788) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7453250302387237781643) (lf 837768490630152199) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96768433111182) (lf 963882476215304246) (lf 96768433111182) (lf 96768433111182)) (node (lf 8855446076609772716176) (lf 1022431475360464928) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 811059) (lf 936831191234347030) (lf 811059) (lf 811059))) (node (node (lf 5838659603) (lf 1035940073541779532) (lf 5838659603) (lf 5838659603)) (node (lf 31339772698647) (lf 9371972912422530613306) (lf 31339772698647) (lf 31339772698647)) (node (lf 1558297154224275530) (lf 114355853721660) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162371) (lf 999887084515196960) (lf 3162371) (lf 3162371))) (node (node (lf 4228128783) (lf 131950456012912) (lf 4228128783) (lf 4228128783)) (node (lf 13624713411) (lf 1080983765390327898) (lf 13624713411) (lf 13624713411)) (node (lf 15101272225) (lf 8191075021639542636556) (lf 15101272225) (lf 15101272225)) (node (lf 3195197) (lf 8191327243009885143088) (lf 3195197) (lf 3195197)))) (node (node (node (lf 319495) (lf 3375481) (lf 319495) (lf 319495)) (node (lf 12416524453) (lf 7896044232040197341236) (lf 12416524453) (lf 12416524453)) (node (lf 130306960629957) (lf 1022407285433204758) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941731) (lf 882786895388966932) (lf 1941731) (lf 1941731))) (node (node (lf 1171595) (lf 98964972961844) (lf 1171595) (lf 1171595)) (node (lf 11879686289) (lf 1026940568519524406) (lf 11879686289) (lf 11879686289)) (node (lf 186922882973764) (lf 1022425978070679588) (lf 186922882973764) (lf 186922882973764)) (node (lf 1859763) (lf 990906277297782806) (lf 1859763) (lf 1859763))) (node (node (lf 5972893717) (lf 117655797940231) (lf 5972893717) (lf 5972893717)) (node (lf 11511308765289750265880) (lf 8855419052257054507084) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15101305051) (lf 972881979761164350) (lf 15101305051) (lf 15101305051)) (node (lf 3244301) (lf 8560036937906308562980) (lf 3244301) (lf 3244301))) (node (node (lf 6509830161) (lf 810742498980167724) (lf 6509830161) (lf 6509830161)) (node (lf 1026932878448541828) (lf 1080989262948466788) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13134568226422340206628) (lf 7969876222341210996748) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3440973) (lf 1044956072177893432) (lf 3440973) (lf 3440973)))) (node (node (node (lf 335889) (lf 3408255) (lf 335889) (lf 335889)) (node (lf 12550758539) (lf 8486466143189543338036) (lf 12550758539) (lf 12550758539)) (node (lf 13624729743) (lf 1130525562327777302) (lf 13624729743) (lf 13624729743)) (node (lf 7315693645) (lf 8559982887014198624278) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715085) (lf 126450682740741) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 131949449314358) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881991) (lf 1044959919260631078) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783975) (lf 972862187813437466) (lf 17114783975) (lf 17114783975))) (node (node (lf 6107127819) (lf 1144034161180262490) (lf 6107127819) (lf 6107127819)) (node (lf 1126004372998013082) (lf 9372026965513663807564) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101321435) (lf 1022439174492110918) (lf 15101321435) (lf 15101321435)) (node (lf 3244321) (lf 7674701308757696561188) (lf 3244321) (lf 3244321))) (node (node (lf 12013887651) (lf 8486340038001930223660) (lf 12013887651) (lf 12013887651)) (node (lf 5436416071) (lf 1022418279878557708) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798886) (lf 8191029986742780477454) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490135) (lf 127558113624124) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548899) (lf 3375461) (lf 1044956073788506192) (lf 548899)) (node (lf 8412526037914533249156) (lf 8855419034664868462636) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 78071969841166) (lf 1663051) (lf 1663051)) (node (lf 66527500738601) (lf 7969849201842958352398) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7379454317793767374980) (lf 1035922479140667397) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1062944631225090188) (lf 1080962874669400116) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16174948557) (lf 1044959918455324698) (lf 16174948557) (lf 16174948557)) (node (lf 13577312605488510795824) (lf 6789194535126662774806) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161207443) (lf 1080966174076698682) (lf 14161207443) (lf 14161207443)) (node (lf 828761849185206420) (lf 8486484160886587736122) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8120901705) (lf 1022435875017654328) (lf 8120901705) (lf 8120901705)) (node (lf 1720444884563640382) (lf 990888685782564896) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 87971266199692) (lf 125352379449349) (lf 87971266199692) (lf 87971266199692)) (node (lf 1564857) (lf 1144031961552978006) (lf 1564857) (lf 1564857)) (node (lf 15101321433) (lf 127558584336488) (lf 15101321433) (lf 15101321433)) (node (lf 3424565) (lf 828759092486406192) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 7046766631) (lf 9372026947921477763116) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386380) (lf 1022421578950361108) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1080992018976014504) (lf 8191075026037589147668) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9887797105876965343236) (lf 981883683739484212) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1450033) (lf 1035940071326974006) (lf 1450033) (lf 1450033)) (node (lf 680003) (lf 120957017284640) (lf 680003) (lf 680003)) (node (lf 2056437) (lf 1044917583901851670) (lf 2056437) (lf 2056437))) (node (node (lf 118207768879251) (lf 1144026463994478599) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 1080966173204283450) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765570287405265141786) (lf 124809065988156) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293443) (lf 7969849211738563002400) (lf 3293443) (lf 3293443))) (node (node (lf 4228079639) (lf 139646433427461) (lf 4228079639) (lf 4228079639)) (node (lf 1613893) (lf 8855464099248444571744) (lf 1613893) (lf 1613893)) (node (lf 827491) (lf 7010555458514021908492) (lf 827491) (lf 827491)) (node (lf 3350935) (lf 972878680487854136) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3473785) (lf 1368199) (lf 1368199)) (node (lf 15637881001) (lf 8855274923874838855732) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132676) (lf 82470016352278) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859787) (lf 990896381558767636) (lf 1859787) (lf 1859787))) (node (node (lf 3288473615) (lf 1144013270325116980) (lf 3288473615) (lf 3288473615)) (node (lf 1466419) (lf 1144034160575987766) (lf 1466419) (lf 1466419)) (node (lf 186922882859028) (lf 1022439172210409508) (lf 186922882859028) (lf 186922882859028)) (node (lf 2023543) (lf 999920073622405142) (lf 2023543) (lf 2023543))) (node (node (lf 10268893333) (lf 1144031961552699399) (lf 10268893333) (lf 10268893333)) (node (lf 101716906541208) (lf 8486511192379956658252) (lf 101716906541208) (lf 101716906541208)) (node (lf 1826911) (lf 1022439173955239998) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 8191147092427720228900) (lf 3211535) (lf 3211535))) (node (node (lf 1319057) (lf 963864884029079596) (lf 1319057) (lf 1319057)) (node (lf 12027736542807803314182) (lf 9372026979807314968678) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 134705812644037) (lf 999920072951316492) (lf 134705812644037) (lf 134705812644037)) (node (lf 3244369) (lf 999903577189630012) (lf 3244369) (lf 3244369)))) (node (node (node (lf 598057) (lf 3539327) (lf 598057) (lf 598057)) (node (lf 33538124898317) (lf 8265123228703135580212) (lf 33538124898317) (lf 33538124898317)) (node (lf 114362766901390) (lf 1022407285701640218) (lf 114362766901390) (lf 114362766901390)) (node (lf 16175177957) (lf 720658407778156566) (lf 16175177957) (lf 16175177957))) (node (node (lf 14027071633) (lf 131950321729590) (lf 14027071633) (lf 14027071633)) (node (lf 33538661834789) (lf 8043699252721969889338) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804250415255) (lf 1022424879364341808) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528440295513) (lf 990896381961420826) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12550627467) (lf 1080987064797626464) (lf 12550627467) (lf 12550627467)) (node (lf 4094124085) (lf 8855419057754612645974) (lf 4094124085) (lf 4094124085)) (node (lf 140202699612375) (lf 120960238510160) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195173) (lf 990910676283883556) (lf 3195173) (lf 3195173))) (node (node (lf 55528357437477) (lf 8043699245025388494892) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973286981) (lf 1022424876948422668) (lf 5973286981) (lf 5973286981)) (node (lf 128108608413863) (lf 990876589946519566) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277145) (lf 8191291221909447508030) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 1044956072580546622) (lf 286725)) (node (lf 88255274414891845003001860) (lf 9371864818334892130348) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512069) (lf 1022439170599796748) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 7010483402019495477262) (lf 1908841) (lf 1908841))) (node (node (lf 1646727) (lf 94566925910060) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 8486511179185817124916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750395977) (lf 124804905009178) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906480301) (lf 990879889018322966) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812111379) (lf 139646432886791) (lf 1812111379) (lf 1812111379)) (node (lf 31339638464533) (lf 918836586618650682) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 1022439173015715888) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693419988264353848) (lf 8560289133987883630618) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 981886983751221386) (lf 123154362990688) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4228341815) (lf 8855446079352376918102) (lf 4228341815) (lf 4228341815)) (node (lf 53332690018385) (lf 1044959922079203408) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211559) (lf 8560081975002093977638) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1138823) (lf 3359079) (lf 1138823) (lf 1138823)) (node (lf 10846928731713944436742) (lf 8855446056262632734764) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14698520779) (lf 1022435872199081998) (lf 14698520779) (lf 14698520779)) (node (lf 108807751488355205487591464) (lf 999920073085534222) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1812062219) (lf 94566053412871) (lf 1812062219) (lf 1812062219)) (node (lf 11879637135) (lf 981886979388424246) (lf 11879637135) (lf 11879637135)) (node (lf 16174948497) (lf 87967574491168) (lf 16174948497) (lf 16174948497)) (node (lf 132506789224625) (lf 7010591492808599076886) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3556941843) (lf 1144016568389681159) (lf 3556941843) (lf 3556941843)) (node (lf 1098979476296204436) (lf 8486511182484352008250) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123159866687688) (lf 1044959920468590648) (lf 123159866687688) (lf 123159866687688)) (node (lf 17114587327) (lf 7969822190140798730272) (lf 17114587327) (lf 17114587327))) (node (node (lf 2214813719) (lf 1144039658738401380) (lf 2214813719) (lf 2214813719)) (node (lf 1515697) (lf 9371954915616207143002) (lf 1515697) (lf 1515697)) (node (lf 15101305049) (lf 990874390789013516) (lf 15101305049) (lf 15101305049)) (node (lf 3277113) (lf 999895880608219184) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1155205) (lf 3359091) (lf 1155205) (lf 1155205)) (node (lf 7046832169) (lf 981883680853508148) (lf 7046832169) (lf 7046832169)) (node (lf 112713566560397) (lf 124809334915092) (lf 112713566560397) (lf 112713566560397)) (node (lf 909411) (lf 6789194534027151147028) (lf 909411) (lf 909411))) (node (node (lf 11611021453) (lf 1026919680147488820) (lf 11611021453) (lf 11611021453)) (node (lf 11216124826914660876304) (lf 1008923970718318646) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134419) (lf 1044959918857977888) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 8560145016600784257046) (lf 2023651) (lf 2023651))) (node (node (lf 1253401) (lf 1035945568885194757) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 8412679180088710447180) (lf 1515577) (lf 1515577)) (node (lf 122610245001371) (lf 124809468690492) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 990906277968871456) (lf 3211529) (lf 3211529))) (node (node (lf 4228046863) (lf 7527082324569524437036) (lf 4228046863) (lf 4228046863)) (node (lf 97926681079912863791333380) (lf 9371981940512506298464) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892579) (lf 7010591487311040937996) (lf 1892579) (lf 1892579)) (node (lf 3293509) (lf 8560145035292481929272) (lf 3293509) (lf 3293509)))) (node (node (node (lf 335879) (lf 3416479) (lf 335879) (lf 335879)) (node (lf 11611234467) (lf 8265060178308352278580) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898083468) (lf 1022431474689376278) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1126029664382959786) (lf 6493947550754970746902) (lf 1126029664382959786) (lf 1126029664382959786))) (node (node (lf 3288604689) (lf 112159112134710) (lf 3288604689) (lf 3288604689)) (node (lf 3691405347) (lf 1144037459110920246) (lf 3691405347) (lf 3691405347)) (node (lf 52232641372183) (lf 124805710315558) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800679) (lf 7674566195271317061658) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563877013) (lf 1080983764853276677) (lf 14563877013) (lf 14563877013)) (node (lf 11584834534455803985946) (lf 8855464088253328293964) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6510338135) (lf 1022435875822960708) (lf 6510338135) (lf 6510338135)) (node (lf 3293461) (lf 7969822192339821985828) (lf 3293461) (lf 3293461))) (node (node (lf 2886000675) (lf 1080958476085542956) (lf 2886000675) (lf 2886000675)) (node (lf 127008023060679) (lf 1022398488668962828) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041039229092) (lf 5903633721598635327502) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424597) (lf 999907975236206652) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286727) (lf 3318163) (lf 8560226107782356140102) (lf 286727)) (node (lf 125906229436579) (lf 8486466138791496826924) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399365) (lf 1022399588314824718) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642343) (lf 738668408241160206) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1646725) (lf 981879285692973100) (lf 1646725) (lf 1646725)) (node (lf 97318390292621) (lf 8486529193584326639668) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716473473078755400) (lf 1022431474957811738) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 8523735143) (lf 7010501420816051503126) (lf 8523735143) (lf 8523735143))) (node (node (lf 3422773267) (lf 963872583764852794) (lf 3422773267) (lf 3422773267)) (node (lf 11363464594523139899412) (lf 8412679170193105797178) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9076798001593970114710) (lf 124806918275128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056379) (lf 8191093047033168429088) (lf 2056379) (lf 2056379))) (node (node (lf 10403094669) (lf 1035953265466703877) (lf 10403094669) (lf 10403094669)) (node (lf 1432213954964701238) (lf 8855464093750886432854) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1585320401457315920) (lf 999917871176597592) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211569) (lf 855775192826740774) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204363) (lf 3211625) (lf 1204363) (lf 1204363)) (node (lf 15503532199) (lf 8855464070661142249516) (lf 15503532199) (lf 15503532199)) (node (lf 1663115) (lf 1022405086275698708) (lf 1663115) (lf 1663115)) (node (lf 132506789388489) (lf 8191029990041315360788) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476787339) (lf 98965106638900) (lf 11476787339) (lf 11476787339)) (node (lf 12819193999) (lf 1080966172666970166) (lf 12819193999) (lf 12819193999)) (node (lf 132505178579089) (lf 1130507970812559392) (lf 132505178579089) (lf 132505178579089)) (node (lf 974931) (lf 855766396733718550) (lf 974931) (lf 974931))) (node (node (lf 12147957909) (lf 1008918475777507404) (lf 12147957909) (lf 12147957909)) (node (lf 34638441930791) (lf 8486529196882861523002) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008925627905540248) (lf 124807723647036) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2089185) (lf 936836688792485920) (lf 2089185) (lf 2089185))) (node (node (lf 2214780943) (lf 1144040757645852677) (lf 2214780943) (lf 2214780943)) (node (lf 4765294659) (lf 9371972930014716657754) (lf 4765294659) (lf 4765294659)) (node (lf 15101304993) (lf 7010483400919983849484) (lf 15101304993) (lf 15101304993)) (node (lf 3440955) (lf 990906279042613296) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1105927) (lf 3539315) (lf 1105927) (lf 1105927)) (node (lf 12416524455) (lf 98964100005940) (lf 12416524455) (lf 12416524455)) (node (lf 114912724033677) (lf 1022401787874983958) (lf 114912724033677) (lf 114912724033677)) (node (lf 811051) (lf 7969822183543728963604) (lf 811051) (lf 811051))) (node (node (lf 1171471) (lf 1035926879402246196) (lf 1171471) (lf 1171471)) (node (lf 1450129) (lf 117655797940278) (lf 1450129) (lf 1450129)) (node (lf 5973368901) (lf 90166597746724) (lf 5973368901) (lf 5973368901)) (node (lf 2056403) (lf 7969885235038023893014) (lf 2056403) (lf 2056403))) (node (node (lf 5972893719) (lf 1080981567373705302) (lf 5972893719) (lf 5972893719)) (node (lf 66524279136281) (lf 9371909871923351961676) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224362949183415074970) (lf 1022424880303865918) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326217) (lf 999920074293493792) (lf 3326217) (lf 3326217))) (node (node (lf 10551960982613441822734) (lf 8412526040109193527340) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 918844288368394372) (lf 8855473108646722584676) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 59930430971973) (lf 7674701295563557027852) (lf 59930430971973) (lf 59930430971973)) (node (lf 3260743) (lf 990910677626060856) (lf 3260743) (lf 3260743)))) (node (node (node (lf 335877) (lf 3539325) (lf 335877) (lf 335877)) (node (lf 1532075) (lf 9371864822732938641460) (lf 1532075) (lf 1532075)) (node (lf 14966988999) (lf 120956346195990) (lf 14966988999) (lf 14966988999)) (node (lf 7584194637) (lf 7969687076654419230742) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715087) (lf 123154228576310) (lf 10805715087) (lf 10805715087)) (node (lf 12550840499) (lf 1144039658134208566) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038389123694614) (lf 1022435873809694758) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798647) (lf 8191147086930162090010) (lf 7986798647) (lf 7986798647))) (node (node (lf 7969822190145161576596) (lf 119854821228549) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 102816351084699) (lf 1035940072535146572) (lf 102816351084699) (lf 102816351084699)) (node (lf 8523604059) (lf 1022431477910601798) (lf 8523604059) (lf 8523604059)) (node (lf 3326231) (lf 936838887815741476) (lf 3326231) (lf 3326231))) (node (node (lf 12013838499) (lf 7896044227642150830124) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 1022407284762116108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 7010438366023221690382) (lf 1892455) (lf 1892455)) (node (lf 3408215) (lf 120960775290940) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548875) (lf 3473761) (lf 990910679236673616) (lf 548875)) (node (lf 125906229502117) (lf 8265123224305089069100) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638077641) (lf 1022408384407977998) (lf 15638077641) (lf 15638077641)) (node (lf 62129454227529) (lf 855761998687207438) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1384601) (lf 1008900883591462956) (lf 1384601) (lf 1384601)) (node (lf 1062946280693907620) (lf 8855473082258443518004) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12396716473473078722576) (lf 124809334964250) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129454063665) (lf 7305658333195195957270) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 1035930175722176517) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 9371909862027747311674) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769431) (lf 1022425979412856888) (lf 66526963769431) (lf 66526963769431)) (node (lf 25502253116) (lf 7010555469509138186272) (lf 25502253116) (lf 25502253116))) (node (node (lf 14832378005) (lf 1080989263820882020) (lf 14832378005) (lf 14832378005)) (node (lf 17114325179) (lf 1035945570093285462) (lf 17114325179) (lf 17114325179)) (node (lf 15101321437) (lf 122060555444318) (lf 15101321437) (lf 15101321437)) (node (lf 3326257) (lf 990896382766727206) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597587) (lf 3342697) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 1035922480349102124) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 1022418280415428628) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855486620552901755048) (lf 7010483405318030360596) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1155085) (lf 918833288956182580) (lf 1155085) (lf 1155085)) (node (lf 104465417191566) (lf 981896874993221686) (lf 104465417191566) (lf 104465417191566)) (node (lf 1728595) (lf 1130517866417356832) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 972859988790181910) (lf 679987) (lf 679987))) (node (node (lf 47832446984211) (lf 112158239719429) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638307680279) (lf 8855473085556978401338) (lf 34638307680279) (lf 34638307680279)) (node (lf 1558297154224275482) (lf 124808529051708) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195139) (lf 7231979448788838760480) (lf 3195139) (lf 3195139))) (node (node (lf 6375612431) (lf 1144046255673950320) (lf 6375612431) (lf 6375612431)) (node (lf 14161584323) (lf 9372026973210245202010) (lf 14161584323) (lf 14161584323)) (node (lf 15101206689) (lf 7010501415318493364236) (lf 15101206689) (lf 15101206689)) (node (lf 3244349) (lf 999920075367235632) (lf 3244349) (lf 3244349)))) (node (node (node (lf 581639) (lf 3408249) (lf 581639) (lf 581639)) (node (lf 15637749925) (lf 8043618184630142189620) (lf 15637749925) (lf 15637749925)) (node (lf 121509793800333) (lf 1022408384944848918) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056429) (lf 936830091722719252) (lf 2056429) (lf 2056429))) (node (node (lf 1187857) (lf 98964099989511) (lf 1187857) (lf 1187857)) (node (lf 16174686381) (lf 1035947767908483126) (lf 16174686381) (lf 16174686381)) (node (lf 186922882973716) (lf 1022431475628900388) (lf 186922882973716) (lf 186922882973716)) (node (lf 1728691) (lf 8191291199919214952470) (lf 1728691) (lf 1728691))) (node (node (lf 3825475609) (lf 117656804851798) (lf 3825475609) (lf 3825475609)) (node (lf 11511308765289616048152) (lf 981896877006602316) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14832853197) (lf 1022435875420307518) (lf 14832853197) (lf 14832853197)) (node (lf 3293453) (lf 6789194542823244169252) (lf 3293453) (lf 3293453))) (node (node (lf 1297089471455625232) (lf 9371756731943835041836) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1026932878649892996) (lf 9372026978707803340900) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13134568224772871192612) (lf 8560172032700990390284) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3457357) (lf 936853181466918972) (lf 3457357) (lf 3457357)))) (node (node (node (lf 598033) (lf 3441023) (lf 598033) (lf 598033)) (node (lf 1417261) (lf 8855401024664405458996) (lf 1417261) (lf 1417261)) (node (lf 14966939791) (lf 1044959918186889238) (lf 14966939791) (lf 14966939791)) (node (lf 7315693613) (lf 6125039690877872898070) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456909) (lf 126452763508790) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 1144046255204073526) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881943) (lf 1022418282294476848) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783959) (lf 999883785980313626) (lf 17114783959) (lf 17114783959))) (node (node (lf 6107389979) (lf 1035951066443415557) (lf 6107389979) (lf 6107389979)) (node (lf 1126002723126591642) (lf 1144026463994839116) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101321431) (lf 1044959921408114758) (lf 15101321431) (lf 15101321431)) (node (lf 3277089) (lf 990896382632509476) (lf 3277089) (lf 3277089))) (node (node (lf 8338730055520019054755) (lf 837764096744439852) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286983) (lf 76972458213388) (lf 5973286983) (lf 5973286983)) (node (lf 108203214755541699262988326) (lf 5903651735997144842254) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178841) (lf 990899682912272446) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 999920078051590232) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 981879284820557868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6107537483) (lf 124804099702798) (lf 6107537483) (lf 6107537483)) (node (lf 66528037642313) (lf 990896381156114446) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1138699) (lf 1035922479140667399) (lf 1138699) (lf 1138699)) (node (lf 1062946280693858444) (lf 9372026952319524274228) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027432081) (lf 1022407286104293408) (lf 14027432081) (lf 14027432081)) (node (lf 16175177961) (lf 792716001816215574) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013756563) (lf 1080966172666970119) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319140) (lf 8855419042361449857082) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8120901657) (lf 120958627897400) (lf 8120901657) (lf 8120901657)) (node (lf 1720444884563509310) (lf 8191147090228696973344) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 120957017735316) (lf 125353252028516) (lf 120957017735316) (lf 120957017735316)) (node (lf 12819243169) (lf 8412724223781565628506) (lf 12819243169) (lf 12819243169)) (node (lf 123710025179297) (lf 1044959923018727518) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473717) (lf 8191183127821809025072) (lf 3473717) (lf 3473717)))) (node (node (node (lf 106501) (lf 3375473) (lf 106501) (lf 106501)) (node (lf 3288670245) (lf 1144008871808794668) (lf 3288670245) (lf 3288670245)) (node (lf 12249124496039062568972) (lf 1022424877485293588) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909421) (lf 6493992585651732906004) (lf 909421) (lf 909421))) (node (node (lf 81000834017446539126980612) (lf 981883680853491719) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695672361) (lf 1080976068271767606) (lf 62125695672361) (lf 62125695672361)) (node (lf 679955) (lf 124809335013408) (lf 679955) (lf 679955)) (node (lf 2007267) (lf 7674701301061115166742) (lf 2007267) (lf 2007267))) (node (node (lf 83573018345606) (lf 1144026464598868044) (lf 83573018345606) (lf 83573018345606)) (node (lf 93694038668630720082395158) (lf 9372026955618059157562) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122610379350171) (lf 138003205521468) (lf 122610379350171) (lf 122610379350171)) (node (lf 3416479) (lf 990896382364074016) (lf 3416479) (lf 3416479))) (node (node (lf 6375563287) (lf 139646903238776) (lf 6375563287) (lf 6375563287)) (node (lf 5167947843) (lf 1026943868396666976) (lf 5167947843) (lf 5167947843)) (node (lf 843875) (lf 7231916387398939181068) (lf 843875) (lf 843875)) (node (lf 3547567) (lf 120958627577912) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123428) (lf 837768494790950964) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8117504253868195217548) (lf 124804636573718) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859755) (lf 8191210134026410508308) (lf 1859755) (lf 1859755))) (node (node (lf 5435957263) (lf 1144013269854748679) (lf 5435957263) (lf 5435957263)) (node (lf 3691421747) (lf 1026943867054456886) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1044959919126413348) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 1044956069896192022) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805780631) (lf 1144031962157006934) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 8855446073854818779212) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 1130525565012131902) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178773) (lf 8560081973902582349860) (lf 3178773) (lf 3178773))) (node (node (lf 1843361) (lf 981879282806997036) (lf 1843361) (lf 1843361)) (node (lf 98531217821732469624815622) (lf 1144040757646000230) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474179749) (lf 5534689832924518449166) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260753) (lf 120959432949820) (lf 3260753) (lf 3260753)))) (node (node (node (lf 79791760605869320014184452) (lf 8925921287) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538393350181) (lf 8855419039062914973748) (lf 33538393350181) (lf 33538393350181)) (node (lf 122059750981774) (lf 1022408385213284378) (lf 122059750981774) (lf 122059750981774)) (node (lf 16175177933) (lf 7010483406417541988374) (lf 16175177933) (lf 16175177933))) (node (node (lf 14027202705) (lf 131948911968263) (lf 14027202705) (lf 14027202705)) (node (lf 33538661834773) (lf 8265060181606887161914) (lf 33538661834773) (lf 33538661834773)) (node (lf 118211661586583) (lf 1022431476434206768) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440295481) (lf 8191210137324945391642) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14698111115) (lf 1080987064931844192) (lf 14698111115) (lf 14698111115)) (node (lf 4094124077) (lf 981902374564741206) (lf 4094124077) (lf 4094124077)) (node (lf 17114587355) (lf 124809335406672) (lf 17114587355) (lf 17114587355)) (node (lf 3227941) (lf 999920074561929252) (lf 3227941) (lf 3227941))) (node (node (lf 55528894308389) (lf 8265060173910305767468) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047028805) (lf 1022425976460066828) (lf 7047028805) (lf 7047028805)) (node (lf 1108013067185963206) (lf 8191048001141289992206) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3293529) (lf 8560226103384309628990) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 548869) (lf 3473755) (lf 8560289153779092930622) (lf 548869)) (node (lf 99517145063587) (lf 8043744281021662281772) (lf 99517145063587) (lf 99517145063587)) (node (lf 14027399367) (lf 1130525561656688652) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243941) (lf 7969714093854136991758) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187973) (lf 94561624227847) (lf 1187973) (lf 1187973)) (node (lf 90673421184014633310388236) (lf 8855446060660679245876) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 62128917192781) (lf 1130507970409906202) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994217999302828) (lf 8191075027137100775446) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3422724115) (lf 139647037456438) (lf 3422724115) (lf 3422724115)) (node (lf 33538661720085) (lf 9371864826031473524794) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571222) (lf 1130525564072607792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693419987324829752) (lf 6789140497428692369440) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 10805797013) (lf 1144037459110920197) (lf 10805797013) (lf 10805797013)) (node (lf 69823216705591) (lf 1008923972329013334) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018337) (lf 120960775381080) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309863) (lf 828753594928267302) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (node (lf 10847144904496058220550) (lf 1008900882584829996) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758980235) (lf 124809334865934) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205353373736) (lf 5903633724897170210836) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9597722763) (lf 1144008871808172039) (lf 9597722763) (lf 9597722763)) (node (lf 12819243151) (lf 1008908577555300406) (lf 12819243151) (lf 12819243151)) (node (lf 123709085556937) (lf 124805307662368) (lf 123709085556937) (lf 123709085556937)) (node (lf 16174948529) (lf 7969822184643240591382) (lf 16174948529) (lf 16174948529))) (node (node (lf 3556974613) (lf 1144016568994218042) (lf 3556974613) (lf 3556974613)) (node (lf 34638441930803) (lf 8855446063959214129210) (lf 34638441930803) (lf 34638441930803)) (node (lf 1008925627905540248) (lf 104460248924220) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1148555360443547838) (lf 8191183119025716002848) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 2214813711) (lf 1080990361923141637) (lf 2214813711) (lf 2214813711)) (node (lf 1515681) (lf 8486529214475047567450) (lf 1515681) (lf 1515681)) (node (lf 123709890961569) (lf 8191029985643268849676) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309881) (lf 990896383437815856) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1220741) (lf 3391859) (lf 1220741) (lf 1220741)) (node (lf 7046897705) (lf 1008905279020384308) (lf 7046897705) (lf 7046897705)) (node (lf 121509793849485) (lf 1022439171136667668) (lf 121509793849485) (lf 121509793849485)) (node (lf 909387) (lf 792714902304587796) (lf 909387) (lf 909387))) (node (node (lf 13758505101) (lf 1035926877187244037) (lf 13758505101) (lf 13758505101)) (node (lf 1450157) (lf 1026938369496236086) (lf 1450157) (lf 1450157)) (node (lf 14698569923) (lf 1022408385884373028) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 990899680227917846) (lf 2023635) (lf 2023635))) (node (node (lf 1677910037) (lf 1035945570965700694) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813353) (lf 8486466156383682871372) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029675210) (lf 138003608223804) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227913) (lf 8191291205416773091360) (lf 3227913) (lf 3227913))) (node (node (lf 6375530511) (lf 7896017206044386557996) (lf 6375530511) (lf 6375530511)) (node (lf 112713432342723) (lf 1080987063925211232) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859779) (lf 7231952416195958210572) (lf 1859779) (lf 1859779)) (node (lf 3342661) (lf 990899682509619256) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598023) (lf 3441021) (lf 598023) (lf 598023)) (node (lf 12550774955) (lf 8486421107193269551156) (lf 12550774955) (lf 12550774955)) (node (lf 14027415751) (lf 1130517865746268182) (lf 14027415751) (lf 14027415751)) (node (lf 1941613) (lf 693636810013884438) (lf 1941613) (lf 1941613))) (node (node (lf 5436088337) (lf 112155286749191) (lf 5436088337) (lf 5436088337)) (node (lf 3691405331) (lf 1035953265466703926) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038939215151174) (lf 1022424878693253158) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800663) (lf 7969714100451206758426) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416458905) (lf 1080983766262743130) (lf 12416458905) (lf 12416458905)) (node (lf 11584825526706189451290) (lf 1026932873280389196) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 8523620447) (lf 124809335308356) (lf 8523620447) (lf 8523620447)) (node (lf 3326229) (lf 990893084097576996) (lf 3326229) (lf 3326229))) (node (node (lf 87650737709102135901454371) (lf 94566053494828) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14430036163) (lf 1022399588180606988) (lf 14430036163) (lf 14430036163)) (node (lf 8707908163813707907236) (lf 6493929531958414721038) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3473749) (lf 972891874627551292) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548871) (lf 3375457) (lf 990910678565584966) (lf 548871)) (node (lf 99517413531813) (lf 8855401020266358947884) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270277) (lf 1022401787338113038) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243913) (lf 7010501416418004992014) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1253521) (lf 981879282806915079) (lf 1253521) (lf 1253521)) (node (lf 97318390243469) (lf 8855464075059188760628) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632368042000) (lf 1130517866014703642) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1974385) (lf 8191093041535610290198) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 1008908580038639674) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 8486466146488078221370) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 1022421581366280248) (lf 1777753) (lf 1777753)) (node (lf 3113068) (lf 6789149504627947126816) (lf 3113068) (lf 3113068))) (node (node (lf 14832328853) (lf 1035953267547095140) (lf 14832328853) (lf 14832328853)) (node (lf 1564859) (lf 1026938370838528086) (lf 1564859) (lf 1564859)) (node (lf 1585320401457315872) (lf 1022439175700070488) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244337) (lf 972868784883204134) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 3228009) (lf 1335435) (lf 1335435)) (node (lf 15503515811) (lf 1026915281094344748) (lf 15503515811) (lf 15503515811)) (node (lf 14698504387) (lf 1022407285298987028) (lf 14698504387) (lf 14698504387)) (node (lf 132506789388457) (lf 6051252713483388846100) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476885643) (lf 837768490630152197) (lf 11476885643) (lf 11476885643)) (node (lf 12819161231) (lf 102262634922038) (lf 12819161231) (lf 12819161231)) (node (lf 132506252353737) (lf 1022424878290599968) (lf 132506252353737) (lf 132506252353737)) (node (lf 974899) (lf 882787994900594710) (lf 974899) (lf 974899))) (node (node (lf 810731505810817156) (lf 1026932871938015239) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638441930775) (lf 8855464078357723643962) (lf 34638441930775) (lf 34638441930775)) (node (lf 123159866572952) (lf 108858295500860) (lf 123159866572952) (lf 123159866572952)) (node (lf 1974497) (lf 972865486348320800) (lf 1974497) (lf 1974497))) (node (node (lf 4228128791) (lf 1144040757645852679) (lf 4228128791) (lf 4228128791)) (node (lf 97322144410151951708749891) (lf 8855473103149164445786) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101272273) (lf 7674566187574735667212) (lf 15101272273) (lf 15101272273)) (node (lf 3506491) (lf 8191291214212866113584) (lf 3506491) (lf 3506491)))) (node (node (node (lf 122887) (lf 3252619) (lf 122887) (lf 122887)) (node (lf 15637749927) (lf 1144013269854765108) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301325) (lf 1022405086409916438) (lf 121510062301325) (lf 121510062301325)) (node (lf 614443) (lf 990893083023835156) (lf 614443) (lf 614443))) (node (node (lf 1215980696489771014) (lf 1080962875541815348) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1974449) (lf 1144031961552699446) (lf 1974449) (lf 1974449)) (node (lf 5973368853) (lf 124805576097828) (lf 5973368853) (lf 5973368853)) (node (lf 2056371) (lf 990900779739562006) (lf 2056371) (lf 2056371))) (node (node (lf 2214797333) (lf 117655797940229) (lf 2214797333) (lf 2214797333)) (node (lf 66524279119897) (lf 8265123241897275113548) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956382669815962) (lf 1022431477373730878) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178765) (lf 1044956070567280672) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 8486313016404165951532) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 1035953266674679908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139018789) (lf 7969849200743446724620) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293511) (lf 8191327247407931654200) (lf 3293511) (lf 3293511)))) (node (node (node (lf 598021) (lf 3359103) (lf 598021) (lf 598021)) (node (lf 1400971) (lf 8043744285419708792884) (lf 1400971) (lf 1400971)) (node (lf 14027382927) (lf 124809334931478) (lf 14027382927) (lf 14027382927)) (node (lf 7584194605) (lf 990876590483390486) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456911) (lf 123154362794038) (lf 11879456911) (lf 11879456911)) (node (lf 12148170915) (lf 126451891093558) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 124809335062566) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 855768595756974106) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 119855693889626) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078634) (lf 9371981929517390020684) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8523604055) (lf 1022435875957178438) (lf 8523604055) (lf 8523604055)) (node (lf 3522847) (lf 120957285400612) (lf 3522847) (lf 3522847))) (node (node (lf 11476983971) (lf 8264979109117012951084) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 1022408384273760268) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 7969669057857863204878) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424599) (lf 999917870841004092) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 8560262142076933308496) (lf 286739)) (node (lf 6641602578041397330052) (lf 8412697176895033917484) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638143177) (lf 1022413881966198798) (lf 15638143177) (lf 15638143177)) (node (lf 62129454227497) (lf 120955809005582) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1646745) (lf 1026915279751708679) (lf 1646745) (lf 1646745)) (node (lf 8707655931444491223180) (lf 1035926878395613236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553901350691461164236816) (lf 1022439171539320858) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510992464) (lf 990883187553255446) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403111059) (lf 1035930175722176519) (lf 10403111059) (lf 10403111059)) (node (lf 134702591025301) (lf 8265123232001670463546) (lf 134702591025301) (lf 134702591025301)) (node (lf 8120967257) (lf 1022431476971077688) (lf 8120967257) (lf 8120967257)) (node (lf 2089087) (lf 7674638256163890004000) (lf 2089087) (lf 2089087))) (node (node (lf 14832377997) (lf 1080989262411497479) (lf 14832377997) (lf 14832377997)) (node (lf 12819308721) (lf 1080981566367072342) (lf 12819308721) (lf 12819308721)) (node (lf 123710025212065) (lf 124809469722718) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195187) (lf 990899681301659686) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1597603) (lf 3359083) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 9371981911925203976236) (lf 3288670247) (lf 3288670247)) (node (lf 12249124497688531386436) (lf 81370504724500) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1049465172316979368) (lf 7969714097152671875092) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42334217674763) (lf 918833285130780679) (lf 42334217674763) (lf 42334217674763)) (node (lf 104465417158798) (lf 1008918473160097846) (lf 104465417158798) (lf 104465417158798)) (node (lf 712787) (lf 1022435873407041568) (lf 712787) (lf 712787)) (node (lf 1666396739890462770) (lf 120956345876502) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5838921751) (lf 1144026463994478597) (lf 5838921751) (lf 5838921751)) (node (lf 30239992635415) (lf 1035930176930496570) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224209946) (lf 138002668585020) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227907) (lf 7305766425083811184672) (lf 3227907) (lf 3227907))) (node (node (lf 6375858209) (lf 1144046255204073479) (lf 6375858209) (lf 6375858209)) (node (lf 14161600707) (lf 1144034160576233562) (lf 14161600707) (lf 14161600707)) (node (lf 8302034753247350751392) (lf 7674584201973245181964) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3309885) (lf 855785088431390776) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1171591) (lf 3424633) (lf 1171591) (lf 1171591)) (node (lf 12416589993) (lf 8264979113515059462196) (lf 12416589993) (lf 12416589993)) (node (lf 130305886822541) (lf 1022413882503069718) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941707) (lf 120956211658772) (lf 1941707) (lf 1941707))) (node (node (lf 1140973581) (lf 98965107179572) (lf 1140973581) (lf 1140973581)) (node (lf 16174686377) (lf 1080983764853276726) (lf 16174686377) (lf 16174686377)) (node (lf 1531272257321074708) (lf 1022435873675477028) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 9224480056518695862450) (lf 990910675344359446) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972959257) (lf 1144031961552699397) (lf 5972959257) (lf 5972959257)) (node (lf 12416622761) (lf 9371927886321861476428) (lf 12416622761) (lf 12416622761)) (node (lf 15101305037) (lf 1130522266477199422) (lf 15101305037) (lf 15101305037)) (node (lf 3326221) (lf 792723698397610020) (lf 3326221) (lf 3326221))) (node (node (lf 1319065) (lf 837764092583657516) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 1144039658134372452) (lf 1630279) (lf 1630279)) (node (lf 130307766132933) (lf 990906276626694156) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490125) (lf 972881979022753852) (lf 3490125) (lf 3490125)))) (node (node (node (lf 335897) (lf 3473791) (lf 335897) (lf 335897)) (node (lf 26941055131661) (lf 963869284357554228) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966907023) (lf 1022405086678351898) (lf 14966907023) (lf 14966907023)) (node (lf 893005) (lf 6493974572352735019030) (lf 893005) (lf 893005))) (node (node (lf 14026940557) (lf 126452897726518) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 139646433427510) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 96763667513392) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 7674701303260138422298) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627475) (lf 1035951068523839584) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 8265123247394833252438) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114603743) (lf 1022435876628267088) (lf 17114603743) (lf 17114603743)) (node (lf 3424547) (lf 8560145024297365651492) (lf 3424547) (lf 3424547))) (node (node (lf 1351717) (lf 9371783753541599313964) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 124803965485068) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563297027211302) (lf 7010456380421731205134) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211609) (lf 7969930293024530235454) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 1044956074325377112) (lf 1138821)) (node (lf 8412526040113757855876) (lf 9371927868729675431980) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6107521091) (lf 1022424877082640398) (lf 6107521091) (lf 6107521091)) (node (lf 66528037642281) (lf 8191210130727875624974) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1006739467) (lf 1035922481355735084) (lf 1006739467) (lf 1006739467)) (node (lf 11879669927) (lf 1144013269855305780) (lf 11879669927) (lf 11879669927)) (node (lf 15101206729) (lf 1022408385615937568) (lf 15101206729) (lf 15101206729)) (node (lf 16175177937) (lf 990888685111476246) (lf 16175177937) (lf 16175177937))) (node (node (lf 14161240211) (lf 102263507845178) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476296319124) (lf 981886981401952314) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103972048137830297584074776) (lf 124809335210040) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1720444884026638398) (lf 828750296393383968) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 120957017735308) (lf 125352379449351) (lf 120957017735308) (lf 120957017735308)) (node (lf 1564849) (lf 8486511200076538052698) (lf 1564849) (lf 1564849)) (node (lf 15101321425) (lf 6051171644292049518604) (lf 15101321425) (lf 15101321425)) (node (lf 3359031) (lf 8560118009296671146032) (lf 3359031) (lf 3359031)))) (node (node (node (lf 172037) (lf 3408241) (lf 172037) (lf 172037)) (node (lf 3825541157) (lf 837768490630168628) (lf 3825541157) (lf 3825541157)) (node (lf 12249124497688531337228) (lf 1022431474555158548) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 893027) (lf 7010501419716539875348) (lf 893027) (lf 893027))) (node (node (lf 9887797121270329483268) (lf 1008905279020367879) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62125695672337) (lf 112158239719478) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107619411) (lf 138003474546720) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 7969849206241004863510) (lf 2007251) (lf 2007251))) (node (node (lf 963853893275631750) (lf 1008923973335646294) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730989123407855654) (lf 1144016568390189114) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439131) (lf 14764761148) (lf 121510733439131) (lf 121510733439131)) (node (lf 3514795) (lf 8191210140623480274976) (lf 3514795) (lf 3514795))) (node (node (lf 4228079631) (lf 139647037456504) (lf 4228079631) (lf 4228079631)) (node (lf 6778560579) (lf 9371972933313251541088) (lf 6778560579) (lf 6778560579)) (node (lf 811075) (lf 7674638245168773726220) (lf 811075) (lf 811075)) (node (lf 3490115) (lf 999900278654730296) (lf 3490115) (lf 3490115)))) (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 9371783757939645825076) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 137998776107030) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056395) (lf 990910675210141716) (lf 2056395) (lf 2056395))) (node (node (lf 2214731789) (lf 1144013270459334708) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 1035951066443415606) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 1022413883576811558) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147495) (lf 8560289131788860375062) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416393367) (lf 1008926172224684122) (lf 12416393367) (lf 12416393367)) (node (lf 34638710399003) (lf 1008918474770874444) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825498701915) (lf 1044959920871243838) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195157) (lf 828752495416639524) (lf 3195157) (lf 3195157))) (node (node (lf 2617548835) (lf 1008900880973873196) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504451858438) (lf 1144046255204139120) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 130307497435301) (lf 5903624714399380570126) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293521) (lf 999906875724562492) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1187975) (lf 126452897726469) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 981883682867068980) (lf 26941055082509) (lf 26941055082509)) (node (lf 122059750949006) (lf 1022413882771505178) (lf 122059750949006) (lf 122059750949006)) (node (lf 16175177901) (lf 7305631311597431685142) (lf 16175177901) (lf 16175177901))) (node (node (lf 7674638256168252850316) (lf 131950455947318) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 29140480991253) (lf 8412634134196832010298) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609976533143) (lf 972874283179769904) (lf 122609976533143) (lf 122609976533143)) (node (lf 66527500640313) (lf 8191291202118238208026) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698373275) (lf 123153356161029) (lf 14698373275) (lf 14698373275)) (node (lf 4094074925) (lf 9371927891819419615318) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 138003474939984) (lf 17114587351) (lf 17114587351)) (node (lf 3260709) (lf 1044956070835716132) (lf 3260709) (lf 3260709))) (node (node (lf 55528894341157) (lf 8412634126500250615852) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973352521) (lf 1022431474018287628) (lf 5973352521) (lf 5973352521)) (node (lf 1108013067185963174) (lf 6493974567954688507918) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3342681) (lf 990910678028714046) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 90119) (lf 3490139) (lf 999920076709412932) (lf 90119)) (node (lf 99517413499043) (lf 8265105209906579554348) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564270279) (lf 1044959917515800588) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755045) (lf 990879888481452046) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1253509) (lf 837764097616855084) (lf 1253509) (lf 1253509)) (node (lf 90673421238059478307651596) (lf 1008905280631341108) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750395921) (lf 1022424877887946778) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584211047) (lf 6789140491931134230550) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570207763) (lf 918836587491065914) (lf 5570207763) (lf 5570207763)) (node (lf 11363464596172608782372) (lf 8043744288718243676218) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 9076770979996205891734) (lf 1044959919931719728) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089211) (lf 738678303845810208) (lf 2089211) (lf 2089211))) (node (node (lf 10805797005) (lf 1144037459110920199) (lf 10805797005) (lf 10805797005)) (node (lf 8523341883) (lf 9371954913417183887446) (lf 8523341883) (lf 8523341883)) (node (lf 53332689952801) (lf 124809335472216) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326247) (lf 990893084231794726) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 9371954890327439704108) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 1130525561790906382) (lf 1663171) (lf 1663171)) (node (lf 132506789404901) (lf 6789077440436839301140) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403029131) (lf 1144008872412823596) (lf 10403029131) (lf 10403029131)) (node (lf 12819194023) (lf 1026922976333217846) (lf 12819194023) (lf 12819194023)) (node (lf 132505178579145) (lf 137999447195680) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085497268139327664) (lf 990893083158052886) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10182836929063844724740) (lf 963882479503720524) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772796967) (lf 1008908579166224442) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159866687640) (lf 124807320944700) (lf 123159866687640) (lf 123159866687640)) (node (lf 17114734817) (lf 855771894291857440) (lf 17114734817) (lf 17114734817))) (node (node (lf 4228128795) (lf 1080990363466727526) (lf 4228128795) (lf 4228128795)) (node (lf 1450145) (lf 8855464095949909688410) (lf 1450145) (lf 1450145)) (node (lf 15101305041) (lf 6493974566855176880140) (lf 15101305041) (lf 15101305041)) (node (lf 3359035) (lf 990899681972748336) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1351813) (lf 3424627) (lf 1351813) (lf 1351813)) (node (lf 11342766245) (lf 1035926877187260468) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301381) (lf 1130525562193559572) (lf 121510062301381) (lf 121510062301381)) (node (lf 909355) (lf 7010591491709087449108) (lf 909355) (lf 909355))) (node (node (lf 13758734477) (lf 1035926879268028468) (lf 13758734477) (lf 13758734477)) (node (lf 16174686381) (lf 1035945568885194806) (lf 16174686381) (lf 16174686381)) (node (lf 14698569875) (lf 1022413883442593828) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 8191237156723686408214) (lf 2023603) (lf 2023603))) (node (node (lf 2214797335) (lf 1035945571099918422) (lf 2214797335) (lf 2214797335)) (node (lf 66524279136309) (lf 8855401037858544992332) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675162) (lf 127550328954940) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260681) (lf 990910676015448096) (lf 3260681) (lf 3260681))) (node (node (lf 6375858199) (lf 8043591158634331406380) (lf 6375858199) (lf 6375858199)) (node (lf 125907571876035) (lf 9372026976508780085344) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859747) (lf 855760899175579660) (lf 1859747) (lf 1859747)) (node (lf 3162439) (lf 7969930289725995352120) (lf 3162439) (lf 3162439)))) (node (node (node (lf 139269) (lf 3473789) (lf 139269) (lf 139269)) (node (lf 11611234443) (lf 8855355988668131672116) (lf 11611234443) (lf 11611234443)) (node (lf 14966989003) (lf 972859989528608790) (lf 14966989003) (lf 14966989003)) (node (lf 7584194661) (lf 7010456384819777716246) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436219409) (lf 117656670355510) (lf 5436219409) (lf 5436219409)) (node (lf 3959840787) (lf 1080989262411497526) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215151126) (lf 1022425978204897318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800631) (lf 990879889286758426) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563942553) (lf 1080983764853276679) (lf 14563942553) (lf 14563942553)) (node (lf 11584834533905444192282) (lf 9371972922318135263308) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 69825364451415) (lf 1022439174357893188) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162391) (lf 8560118002699601379364) (lf 3162391) (lf 3162391))) (node (node (lf 11208532131) (lf 1144008871808253996) (lf 11208532131) (lf 11208532131)) (node (lf 15503777987) (lf 1022401787203895308) (lf 15503777987) (lf 15503777987)) (node (lf 9003056068993060733092) (lf 6789077437138304417806) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3490133) (lf 120960238354492) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 8560262136579375169606) (lf 155659)) (node (lf 125905692598437) (lf 963864886311043116) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638012101) (lf 1022405085873045518) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243881) (lf 7010591488410552565774) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1384593) (lf 981879285827190828) (lf 1384593) (lf 1384593)) (node (lf 130303739076749) (lf 1026919679140855860) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716465226405969936) (lf 1022435873004388378) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129856913489) (lf 6789149499130388987926) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10403094675) (lf 1008908580172857402) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 8855401027962940342330) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288983) (lf 882806688678707256) (lf 6510288983) (lf 6510288983)) (node (lf 25502253116) (lf 7010510433512864399392) (lf 25502253116) (lf 25502253116))) (node (node (lf 14832328845) (lf 1035953265466703879) (lf 14832328845) (lf 14832328845)) (node (lf 17114325179) (lf 9371972927815693402198) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401457250336) (lf 1130525566756962392) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260721) (lf 120957419618342) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597579) (lf 3260777) (lf 1597579) (lf 1597579)) (node (lf 1035920284480454790) (lf 9371972904725949218860) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698504331) (lf 1022408384810631188) (lf 14698504331) (lf 14698504331)) (node (lf 1080992019110461640) (lf 6789122476433113088020) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624369291) (lf 837768495663366196) (lf 13624369291) (lf 13624369291)) (node (lf 104465417191590) (lf 1144016568389681206) (lf 104465417191590) (lf 104465417191590)) (node (lf 132506252353681) (lf 1022425977802244128) (lf 132506252353681) (lf 132506252353681)) (node (lf 811091) (lf 891795194289553430) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 1035940071326973957) (lf 1237015) (lf 1237015)) (node (lf 65425170178103) (lf 1026922977675739194) (lf 65425170178103) (lf 65425170178103)) (node (lf 1794139) (lf 124807857881148) (lf 1794139) (lf 1794139)) (node (lf 17047617760) (lf 120957016965152) (lf 17047617760) (lf 17047617760))) (node (node (lf 6375612439) (lf 131950321795184) (lf 6375612439) (lf 6375612439)) (node (lf 13356277955) (lf 9371981937213971415130) (lf 13356277955) (lf 13356277955)) (node (lf 123709622460577) (lf 990879888347234316) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522875) (lf 990910677089189936) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 3309943) (lf 188423) (lf 188423)) (node (lf 11879653541) (lf 7527109350565335220276) (lf 11879653541) (lf 11879653541)) (node (lf 130306155323533) (lf 1130491477466808342) (lf 130306155323533) (lf 130306155323533)) (node (lf 13355938164704931299370) (lf 855765297222090772) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1187983) (lf 98964099989509) (lf 1187983) (lf 1187983)) (node (lf 11879686313) (lf 1008926169741606966) (lf 11879686313) (lf 11879686313)) (node (lf 5973254165) (lf 1022424878559035428) (lf 5973254165) (lf 5973254165)) (node (lf 1859795) (lf 8191246163922941165590) (lf 1859795) (lf 1859795))) (node (node (lf 3825410069) (lf 117656670634070) (lf 3825410069) (lf 3825410069)) (node (lf 11511025036863824265240) (lf 8412697194487219961932) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709890977997) (lf 1130517868430622782) (lf 123709890977997) (lf 123709890977997)) (node (lf 3195149) (lf 6789149506826970382372) (lf 3195149) (lf 3195149))) (node (node (lf 6509830169) (lf 8855247897879028072492) (lf 6509830169) (lf 6509830169)) (node (lf 1026930679425286276) (lf 9371981942711529554020) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13134568226422340206660) (lf 8560145011103226118156) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3342663) (lf 999920075904106552) (lf 3342663) (lf 3342663)))) (node (node (node (lf 204817) (lf 3383707) (lf 204817) (lf 204817)) (node (lf 12550758563) (lf 8265105214304626065460) (lf 12550758563) (lf 12550758563)) (node (lf 14966988943) (lf 1022439171270885398) (lf 14966988943) (lf 14966988943)) (node (lf 893029) (lf 8191048005539336503318) (lf 893029) (lf 893029))) (node (node (lf 14026940559) (lf 125353251864630) (lf 14026940559) (lf 14026940559)) (node (lf 12148170899) (lf 1144040757645852726) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 1130525563401519142) (lf 119311441748119) (lf 119311441748119)) (node (lf 113039213253971785714155574) (lf 936833390257602586) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 6107127827) (lf 1144034161046044762) (lf 6107127827) (lf 6107127827)) (node (lf 1126004372998078618) (lf 1080976068808933452) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025195735) (lf 124809335324742) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211553) (lf 999889283538452516) (lf 3211553) (lf 3211553))) (node (node (lf 12013854883) (lf 8412553061706957799468) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 1022413881831981068) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798918) (lf 990874390923231246) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473751) (lf 122060555403324) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 999920077514719312) (lf 548883)) (node (lf 8412490009117514285188) (lf 8486484153190006341676) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262142083443769540) (lf 1022418280012775438) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500738633) (lf 999877188910546958) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1646761) (lf 1026915282100977708) (lf 1646761) (lf 1646761)) (node (lf 1062946280693907596) (lf 9371981916323250487348) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15101206733) (lf 1130525562596212762) (lf 15101206733) (lf 15101206733)) (node (lf 13577312605488510992432) (lf 8191102048734865047574) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013723795) (lf 1080966172666970117) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 8412697184591615311930) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288921) (lf 1130517868027969592) (lf 6510288921) (lf 6510288921)) (node (lf 1720444884563640414) (lf 7969786161343779700768) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14832279693) (lf 1080989263955099748) (lf 14832279693) (lf 14832279693)) (node (lf 12819308705) (lf 9372026971011221946454) (lf 12819308705) (lf 12819308705)) (node (lf 123710025179345) (lf 138003609256030) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277107) (lf 990910676418101286) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 1080958476622889004) (lf 3825541159) (lf 3825541159)) (node (lf 12248998395249496195084) (lf 124804502355988) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1080992019110232232) (lf 990879888884105236) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9887652990688889487364) (lf 963869285229969460) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 104465014505614) (lf 1026932871938015286) (lf 104465014505614) (lf 104465014505614)) (node (lf 745555) (lf 1130522264463933472) (lf 745555) (lf 745555)) (node (lf 2023669) (lf 999881586957058070) (lf 2023669) (lf 2023669))) (node (node (lf 84023517546404981246148614) (lf 1144026464464650316) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 9371981919621785370682) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558295504352788506) (lf 118753900298300) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260675) (lf 7674701306558673305632) (lf 3260675) (lf 3260675))) (node (node (lf 1812127759) (lf 1144046255808168048) (lf 1812127759) (lf 1812127759)) (node (lf 8338874188302428700867) (lf 8486529217773582450784) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 8191093036038052151308) (lf 1859683) (lf 1859683)) (node (lf 3162431) (lf 936849882932019256) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 15637815465) (lf 8412553066105004310580) (lf 15637815465) (lf 15637815465)) (node (lf 130306960629901) (lf 1022418280549646358) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941675) (lf 999880487445430292) (lf 1941675) (lf 1941675))) (node (node (lf 2214731791) (lf 1144013269854748677) (lf 2214731791) (lf 2214731791)) (node (lf 16174686353) (lf 119854821228598) (lf 16174686353) (lf 16174686353)) (node (lf 186922480205844) (lf 124809335046180) (lf 186922480205844) (lf 186922480205844)) (node (lf 16443547829) (lf 8191327228716233981974) (lf 16443547829) (lf 16443547829))) (node (node (lf 5973155865) (lf 1144031962022789206) (lf 5973155865) (lf 5973155865)) (node (lf 12416622745) (lf 8412724216084984234060) (lf 12416622745) (lf 12416622745)) (node (lf 123160135155916) (lf 120959030550590) (lf 123160135155916) (lf 123160135155916)) (node (lf 3162383) (lf 7010555471708161441828) (lf 3162383) (lf 3162383))) (node (node (lf 15100813465) (lf 918828887084285996) (lf 15100813465) (lf 15100813465)) (node (lf 12027664485213765386246) (lf 1080990362460094566) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 130307766132901) (lf 990910674673270796) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211601) (lf 120959030247484) (lf 3211601) (lf 3211601)))) (node (node (node (lf 598041) (lf 3506559) (lf 598041) (lf 598041)) (node (lf 24741897609229) (lf 9371909858729212428340) (lf 24741897609229) (lf 24741897609229)) (node (lf 122059750981830) (lf 1130491477735243802) (lf 122059750981830) (lf 122059750981830)) (node (lf 892973) (lf 6789122477532624715798) (lf 892973) (lf 892973))) (node (node (lf 11879587985) (lf 131948911968261) (lf 11879587985) (lf 11879587985)) (node (lf 31339638579221) (lf 7896125300132025040954) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441649815) (lf 124806381404208) (lf 119311441649815) (lf 119311441649815)) (node (lf 139654554501334) (lf 7969849208440028119066) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 14698111123) (lf 1035951068658057312) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504365) (lf 8412697199984778100822) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967070935) (lf 1130522267685158992) (lf 14967070935) (lf 14967070935)) (node (lf 3178789) (lf 990906278237306916) (lf 3178789) (lf 3178789))) (node (node (lf 55528357404707) (lf 7896125292435443646508) (lf 55528357404707) (lf 55528357404707)) (node (lf 5436416069) (lf 1022421578413490188) (lf 5436416069) (lf 5436416069)) (node (lf 135805324288199) (lf 7969687072256372719630) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227993) (lf 990906279982137406) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 8560289168072744091736) (lf 1204357)) (node (lf 1368103) (lf 8412724198492798189612) (lf 1368103) (lf 1368103)) (node (lf 1679563) (lf 1022425976594284558) (lf 1679563) (lf 1679563)) (node (lf 108807456308923179341512744) (lf 990910674807488526) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1812045835) (lf 1080958476085460999) (lf 1812045835) (lf 1812045835)) (node (lf 11879669903) (lf 918836583665713206) (lf 11879669903) (lf 11879669903)) (node (lf 16174948553) (lf 1022413883174158368) (lf 16174948553) (lf 16174948553)) (node (lf 16175145169) (lf 8191147084731138834454) (lf 16175145169) (lf 16175145169))) (node (node (lf 7748434236364146507923) (lf 1144016568389681157) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 9371927876426256826426) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509769) (lf 1022439173552586808) (lf 123709622509769) (lf 123709622509769)) (node (lf 14093884494345342271550) (lf 7010591498306157215776) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 120956615032972) (lf 125353386246244) (lf 120956615032972) (lf 120956615032972)) (node (lf 1564833) (lf 8855446081551400173658) (lf 1564833) (lf 1564833)) (node (lf 15101321377) (lf 639588116927201292) (lf 15101321377) (lf 15101321377)) (node (lf 3424567) (lf 855780690384879664) (lf 3424567) (lf 3424567)))) (node (node (node (lf 303109) (lf 3457393) (lf 303109) (lf 303109)) (node (lf 7046766629) (lf 918833285130797108) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082885) (lf 1130517865612050452) (lf 114912724082885) (lf 114912724082885)) (node (lf 893003) (lf 7674584206371291693076) (lf 893003) (lf 893003))) (node (node (lf 11610988683) (lf 1026919680013271092) (lf 11610988683) (lf 11610988683)) (node (lf 1369121227708629008) (lf 1144026463994478646) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14698602707) (lf 1022439171941974048) (lf 14698602707) (lf 14698602707)) (node (lf 2007219) (lf 990896381692985366) (lf 2007219) (lf 2007219))) (node (node (lf 117657945956486) (lf 1026938369496236039) (lf 117657945956486) (lf 117657945956486)) (node (lf 93696104730989123407855638) (lf 8043744298613848326220) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 15235514428) (lf 121510733373595) (lf 121510733373595)) (node (lf 3383707) (lf 8560145022098342395936) (lf 3383707) (lf 3383707))) (node (node (lf 6375563279) (lf 810742494550982700) (lf 6375563279) (lf 6375563279)) (node (lf 6778593349) (lf 8855473106447699329120) (lf 6778593349) (lf 6778593349)) (node (lf 811043) (lf 990888684440387596) (lf 811043) (lf 811043)) (node (lf 3178821) (lf 7674701319752812838968) (lf 3178821) (lf 3178821)))) (node (node (node (lf 139271) (lf 3375485) (lf 139271) (lf 139271)) (node (lf 3959791659) (lf 7896125296833490157620) (lf 3959791659) (lf 3959791659)) (node (lf 8707854109071898132620) (lf 1022424877619511318) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056363) (lf 999920073488187412) (lf 2056363) (lf 2056363))) (node (node (lf 3288473613) (lf 102263507337270) (lf 3288473613) (lf 3288473613)) (node (lf 3557187619) (lf 1080987063388209206) (lf 3557187619) (lf 3557187619)) (node (lf 52232775720983) (lf 1022418281623388198) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147479) (lf 720660606801412122) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563877015) (lf 1008926172358901850) (lf 14563877015) (lf 14563877015)) (node (lf 11584834534455804051498) (lf 9371954907919625748556) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6510338139) (lf 1022425980218163268) (lf 6510338139) (lf 6510338139)) (node (lf 3227925) (lf 7010591500505180471332) (lf 3227925) (lf 3227925))) (node (node (lf 2885984291) (lf 1026915279751790636) (lf 2885984291) (lf 2885984291)) (node (lf 12027736550504384708614) (lf 16845135932) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 134705543946405) (lf 8191020979543525720078) (lf 134705543946405) (lf 134705543946405)) (node (lf 3342673) (lf 972886377069330492) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1253511) (lf 810742494416699399) (lf 1253511) (lf 1253511)) (node (lf 33538393350157) (lf 9371927873127721943092) (lf 33538393350157) (lf 33538393350157)) (node (lf 122059348295822) (lf 1022418280818081818) (lf 122059348295822) (lf 122059348295822)) (node (lf 15906676941) (lf 7674566193072293806102) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 8926462006) (lf 1204243) (lf 1204243)) (node (lf 33538930286629) (lf 8486421110491804434490) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116066455) (lf 1022435874480783408) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693419988264484952) (lf 8191327230915257237530) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 120409073868947) (lf 123154228772960) (lf 120409073868947) (lf 120409073868947)) (node (lf 1423171021246464044) (lf 8412724221582542372950) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1144037465621479638) (lf 1022439175163199568) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3309861) (lf 8560289139485441769508) (lf 3309861) (lf 3309861))) (node (node (lf 88253503491431971867082756) (lf 8855355984270085161004) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047094345) (lf 1022435872064864268) (lf 7047094345) (lf 7047094345)) (node (lf 1044962122311188646) (lf 6789122473134578204686) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3359067) (lf 8191327250706466537534) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p34032 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5fc52d912910be21bc3ff87a710ca215c423912d13a20dec12f912f14d219fc54785b9226244cc2ac857d14ea05cc89ac4bd0a6544ce32987250db21bcc5258a7505c212f435a5131870240ba897c17f14b644a442f886f0ffe44aa896c17f14b644a442f886f0ffe1a0c534912b88361cea894c6650e191cfe25e855b0a611cee0b9855f0a6905fe32b873f0e46194c0bf816d06e105fe39d8a7d0e7e15f453a84bd02fe199485a8532a24f05f488a504f82fa40ea39dc73f0a1215ec54e45098a120e2452545098a12200439d887102fe413a284d11502fe05b428451258dc61a2c38b51238cb21b3c2a54341826a0d02284c50920c743f48315121893211e2886c41f08b140962078098a0471c2c8118373204a0bc417990de86470c8c03d50238e1619841378271204543763b887a1909a1e823d2c80b0f49417625e84e6906f1a2438b464f906e193a81bc4290cc5205638586d305e20bcc86e854c8e7f20548868a7d0e7e1c2c2a8817d0a92151c33086d306e91cfe8868a7d02fa0e0440a910f221a29f440a817f0e1641742a78a690cea1c3442f873f10da1c6c3729036a0bb443453e870b20b9447e39d8860a23b19d485b511b8e7e446642f870ea21b443488bc16d222b1c2c135838d06e1444e1358662a223106c818510f8e562a72886c81502fe1cac3968a9d1532442e3349109a1fa42d48315107892e16d2877d0ef0fd90db6385826b07260db43638724a2031a0c880510584ca44060638296a16b42d43ff50d590de1ffa831c5350a66191486a41818e16060421790630e1609c40c08372a09f43fc5254815902a4414385910102fe2354468838f073a2a74397904f13a2099433e8373052e1b4417882f3017e00dc213908ea09f292c82790fea20b440481d89d10cee05fc385836f0d8e1c945258a9d220742dc87f510182fe05b40be8a7d21fa20541c6870b11aa292c87f8a9d0e4a1bcc53a90f9026a3b0287fc6e70e3543f643688710e7e1cec42f880121f920561c690fe8e7b1cf440a50ff8e1609ac1b686c714960e243928a9c8e8f01ec3a38352a1fb14d487dc63f0e1943e608a8140a1ef143c27350f38686149e15c83a88a47148c04a852682ff09ac0bf90f3085229f2879d0f70ad229d20bfd0f714ea05fc2b48a7c82ff156438590f902fe2a742ac870b0d8a43ca87cc17d0a9943de0bf8a9d0de6156487ac70b21e70e3c39250f18e562a1a873c67521d905fe0bf870b21ce0dd42b5850982fa29f2281c5090d8a140a873c6d30ada29d417982f10d8e156446a88d121ce15ac2b28a7d150e060401b83e52142142c290813a82ff05fc87350ef90ae21ca875c42b084e00da0bfc56d14ea0e042ac870b11aa23442b5856514fa2a1c214818102fe12fc86985450a9e29a433a90eb152a43b638690bb21d143ae1f486f50c020ab423f50e98dc61a2c38c45f58b7617d2873c70b0ab215ac2b68a7d206f40dc53a50e58b860fa437a8600906b1cfc41a864ea1c7170435f903320ee09342f148078e7a201a870c8631001437e21790dd885a00da86dc425084200da832d0651001436630285f0a1af209443950d58d561c5a869c5c50b8e00da868c867219f21043e950cd8d2e432e430886310794326122823f1ebd431e816883aa18b1a0c84750c38d121c62860c67f0cc542fe13582b2a17b1704340908ea177429c43650b98e3242de43690b58e7e42ce42f870c904b215c41247ef904e21043f750b185a60a4a857c0c7053142b6170835ea15712fc2a250a98ffe429e437885ea14b0434096435186a201ec3a3c7a3064720e43a34319808e091c0f3821882270c6435f83228223044c08886d4a1470bac1b650a18d8e1b4c280509f808a058404c509d8bf2102483f509b83ce085a84cc37b0f51425e79a83f51e7d425684786630e12060a849c249048e0a4a848c67f0cf618ca847c70b04ca198a846c41f0cc5422e021828f089e032283fc05920fd422602c824b0131421e120834ea10b098434190838846198a840c85d0f1541fe117803507d541f634f84b0a0f7016c2048098a0f3104c34f86368ef321743bc507580b241d283bc24700b2079c1175075845e008404c40018026001c000807b07ae1d043e3c85b0f8d41ce25280988e271e9c3d6873f0e7a217c40385350c7e1c4a838c2650532063c1b9506f8dce0e2438f506d88260262835d06b0e26217c39f87a710860d7c32586b4a0d718f432086b506be211c42b87aaa0d321bc3d3506785c21b9c1b3904b0e31419639d8870a0c71b4c2a646318c62153281dc70b207541162dc8673208941861758320a0bf143c2c5505d885215222f0c5c10bc1416e3849036a0b305cc1b35057a05a203282ac3c9006d414e38484bf0aee10a42a250518e1212fc2bb84290a99411e33b9046a09f21b439f885f2055411e1be870e8f53411c39f885f20861ea439d904d90e21c7431d870ea09721c4824c8630f51411e3d3886d06c21ab438d504583fa174a821c3630c821c3a820c70b06d940fe3ff88010e7e1cec42f8871207b1c3431d8716a07709941b850398b021cba81bc429097e153281ac2e106c940ce178822ea06312dc298502f82e60d8a816c86f10d940ae33b870ca05312dc29950278dce0e2438d50258a961b4c1b950238a9618c626284c7006d18be31780970c61) (ReplayFast.packedGroup 6 0xe1483348338b7645f2418c5bb22c520be33e916a90470164871481d8d0642ba2f9c5bb0be5173e2dc85ce824f00f409345ef8b7617ba100c03f0401080e01f820283ff00fc0ff43c380820f0a05dc03b017502de01d80b6817300ec05c40bd807602f209bc04f026d033602680cc844b0144112422780a2089a111c05104450f6602983d887b7014c1ed43d780a60f5a1efc05307bd0f7602983dc8be316ec2f8481b90c6206a3a5c86f0e95205e43788228fd321bc3f4479d90de1e7200dc83900351df641c877c8fb720e4417478f90721e3a3e5c8390fb51f0641c87ca8e6b213439a47bb909a1f023afc84d0ebd1db63dd876c875b205c1d647f1902e1fc23f3c8170fcd1f5640b87d48c9f2104327480b908220fa0f2c85703c91ff642b88548f33215c3cc47e390ae1f8a3e2c85710391ee63dc87c48fbf1ee441947cf8f721ff23dec7b90fbd1ede3dc87ce8ddf202c37747b5901620c23d8c80b0f691e4640587908f0b202c3c2477f90161dfa3a4c85d0e911cce42e87328f2f21743d8473190b61cc23cac85b0f6d1e0642d87808ddf213c37746b590961ad23bac8490d691d2e42186b4875b1ef41d642e98f2e0ba23a4c79505d107963ba81e480f71d2c03d47438e9201ea3a0c74300f51cde3a0807a80371cdc00d47358e6a006a399c733003543661e08671087602cc14c81f50ba5200634385bb21b11c7e2b5838702e60d8435983630c9a1ab4323871f10e2218c40085388ba316e42e845d38b72174a8bac5c522e9454e02b9152a30f12648b951058d064412855c709215544ee130913aa25315ec89450a5808a429287cc05721f1428e38590a2a137091c84d509d849a4272845c0f5211541e612c9078845f016411743eb80b60faa392c7070e49085e0238216a067016481945498e1215222a3c7090a8d0dd638583748a9b1c242a645458e1215122a5c7090a9507ce2e381f2876f17141db46018b86180209ec0570279050602b8140827f015c09f40c980860322096c045025904ee02b813a8bc717042f145e78b82179a2ffc5c30bfd17f62e185fc8bf7170c2fd4215808e085210ec0470439086602382188437011c10d43cd80920f321e5c04907950f4602483d0879f01241e743d380920f4a1b7c70b06dd0dc6385837086e71c2c1b945e58b8217922f4c5c10bd145c60239170a2db19f48b651238e12448a8c2c37b02e61c4c817518383461632398c7310035460603d81270eba1d0a1dac3eb0b8a0ed436a517f8982130c01b40b18cb6196405890d29fc306840cd80a701913e3e7f085ed1f1d45f634585f0a2f7015402c82b0a2f319cc0fe8282a2ef016c2814f7ba0423dec2e69006a2eb101c20683b6a2e7107c23d4f0b9e1638e41818f24a2e302040138218a2df3b9c74181b71c0d0d460a78350a23319bc88c511b8cde1c3a3c4c8410f11429e0228047186e33341818d0a8a2f1c3c8538516903f159c38b47a7a2361e9a3cdc307103e21043cd516d8086011c8b5c2c704c20a528b4c1fd1999459e1198cf0a2af01ec8ab80bca2cb210440f51638d1617ba3a2c84d0e8a01ea8b0c4932287450c03d515f87aa11e28aec81d10ae2192840c15d01311d9e42d8766908b218c42286b48ebb21743ae474f8e9e4204161515b86f227b28acc9d306f227d28abd14b0e851fde3fb884d22ab1dc40e9515382be04ea257c4af01311e7e42b879e908f215c42386b4a2a321343fb475790b61d5a8a7c6e30d1611ec23c855907aa1c7c86b85ee8fdf1ba427287ef0bdd45363eb914b90ba1d3a8a4c16701ee02628a3c0f9013145161dc84d0a2871d1442687d88ef721343bd514181de026289fc16901310b5e16b82d5013144f612f837b06c544ee16382b2a06343ec818513186c61ebc29c50ab885242aa894c70908521c943628544a15b448c2a58663098e131413388d384c600da467c2f305e2436a436c2e102e6416429987af8f5e1eec4044861870a43fa1a0c6ed06811fb642b87ec905b03ec04c48278f761eba3e9c2c5055d1ce642088268a130e14856417f85c20e0c1af40b582fe2a742848a5b016a29f439c8a990cfa27441bd825f2252217c43787a7070e40ba39cc17f153a1ce405a856b14f91ce60bf8a9d0d12142452d8739070e1c7239cc665216d02d60bf8a9d0caa194c89480b513a219f454c872f0d12218453a84bf0ade15442a2451790da1e9c38c81f78d5a0d7a05ac17f153a142452d825f06f644a443288570fc6219c42087d3103e199446988cf2262191432186890d162a6433d867914d22a3c1e084350b9e174c21d80e107fe08fc0fb80b50c4620b4418884d10161f643a48739092601ec28b84d1097212ec00d513190be21bc3d3817f153a142452d91310d5a0e1c1af513190da05fc54e850914b60e1c38c486190be21bc436817f153a1ffe372856d0e2d05fe3ff8a7d0af605fc52d87ff14fa199432b86550ca644c41bd89d10d0219f4341872b151e2a645348a870b721214894886710c22104431881f0fa620fc407913b0a8a15340c783c1086a174c32281f50d320ae4148513b897e29d489cc56320bd44c68988a4aa26f203c2c6513185c20e0c89884b3097e29d4899c6ed20d544c632a86530a9a05b4894912f86c244b6834885ea1e30b8432a8653206a0d7c0b683810a9a1b1439247ffa1e2)) (q (ReplayFast.packedGroup 6 0x144482e503fa07e418a91fc2eb06e548f64048807104e21dc82c864720dd48ee10985e285cb0b94397522f8cee27fa916c5bb0dd6211a910c2eb06dd428e87e871a92c709ac85142e58aae1c8c0c082e5173e2ec428a896292cf097c1bd817e92cb1ff438149638dc2258c4b38431245a2c6c910896912ca1c44386837b06f219943378a1914f62e9c06386d7042617a414c829b0792098c13383a3006e0bbc18d522d8dc2258c4b38431245a1c34910c86510d21ff439e92210e0548b64b489650cde19dc5d38a1904ca42f4467904085cb06041728383108248b4370883f896e05cc170883ea45b28dc915c0c70d0646b613082c5052d0b960c0857d0a4648b4370922b245e060425b92350dc2466c8d68515101e0d1c1a5858d05ca14cc91cc1a3034e3af291bc63d0e190b9640188070fc621a426987110e1a18f433b884706fe0b943d9875f024d48ae3708b83233604d4288922aa46b050487c811706dd48b65e28b95026a1bb4287922ca4671d2c42f434185c20d02918c097012614b2917cb0f0a2a04d4916d19b24571fac82e52298dc246b2913c77509cd489609a86ed21ef12d487b5223826a417241fc83f0a66192c8dd522186920d2c8b5858d0dfe07441ff9142a43f198414b521d826a1bb482e521b8e260d8290cc15f027d483e8548534a3d3138480851d7842620727eec08d09612aee175831c830347a40c086bd157642bc7ee50ab885215127eec72f03021adc8f488f695772b548eb8ad5030247a456f872f1fba157c8cd880f23d22bc428a858d15763c040b981a715560e3c8004abb8abe466c407916b090214548fe8abb096e05b42998803100e1f8c43484d10e1a0ee4332910c9fbb2b543978adf0d7e1adc2af91fd1576466c40784b715e214548b5858d090207347ee90ab10be43542998173155647c61c7836ea15712dc818870d100619dc3f189e309a6031c09081989fbb12dc0b6818f0a66200c40387e310d2134438683b90cca19dc22e89e30cc20a5c6c9c39d0e4906068f491f10302483c3958af31b2615b47ee4d93a3d21cac57990ab23d2364c56484b50dca2bc4288901b0b623d2c90c871b200221cc1cc87e305ee211c2698a4905b2048418e5219834e06b478090f91db1485e76b81ab1c4148560ad813aa41f06048f891e915be483c57885152427406c8558522a41f158c7eed0ab159106068f885510e5e2b7c8f891e90302158c56488fd8de623de1c8872483032b7c2a98abb230a21a439e88650ffa1f8c57885150b1a162c0e781d10902120c2148477030223dc21984d1096a2b241f283e107963f7247bcfed1b92148c0c7905a830323f447b88fb11f20604555837906f629244f1920f09a2136435584bb0dfe1c0c093824524231d743a0520f87720f04573920d84261a042f44181871e05f40c0881506dd482e046852ca3e32b548eb91f0a41319fc1e751f1a3d247c28fed185215244428ebc4b70e562bc457986db0ad6475a8f8cadf0abe466c42984b70e5e2bc428a91f10a6605b40b98aab071e1c94363836ea3d347f42b891e8a40f108c8ee520582fa480a8fcc265208147a68fe857b15e62b7c2ac857715921b9425a850f23ce10a48ed858b090247e4432885f0fda40b48f484e6a3f346143868abb0cee154c8fc52038846154c2a551fd95aa47f490142f78fc61ff442384d305ee1c0a901c72f0ab22b548cd8853101e2b7c47b88fb15e215f456486df22fa144c2c692018b161c0c37f81cf03a247fe1ff82452287450c24751fd8e562bcc57885590ae62b2425e91fb8db6475a8fcd1dd13c547de88f870ca3eb19bc386518389ce460c29951f384ca428a8f8c803100e1f8c43484d109a61c3438883b90cca19bc33b8ae713c617842f4860304261c141808a48a3df081c14951ed896e475a871c42321c547ae1f48476a3d306b438d51e78dca143c8f2d1db0b19478e1d983caa3c302cc14451df871a467a8eec683018e117a8ebd19b207e14c443891d6a3b7203c406911f205a40f28ecd02d0a62475e3228716a3ab180c1ea85faa3a7180c28686fea3a342ec38741eb83d608528e7c17d204547363f38868a3970b741bc912fa25e1c3a3bac7f10ee9472637886010bf6093431c51c78276141a8e2c8690e19470e1b3825d0cc547063dc807aa37f205c42851bda23e1faa8ddc8070ee942b61e090aca373447c42951b7822a46d60ae813aa36705a429651b18c0e1c028d7c26506e544de8cd9136a35b14548cd88530e0546ae15982b504d208ba3c8c7910e8546a68d18534a34f1d0c3c882c0a34b181c42ec67110b942b68569110a34742a438751a18cee1c3a8cfc26b208146762a98458a337438488f9030a333143c8cbc4b509a1465609b87670e6d464e24b9191883e11da8c7c2cb059202628c6c41b0e7d462e2e784d123131f9c41051858cea1c32857c429215d45f633a90b522c545ae28a858aa2c712f48abc41b0a61438e2a78544a15f15442a242d184ae18ca167c2d1059e0262856c4d10fc6200a838c1150275419e28a86fe90df1d0c3c882c290db140c28084c30275218e2b784bf0a8921761e085ce90b7144c37f485784ae18da42ac3af07d5213e3988736909b144437f484b8076455a424c7092159210e38590709083097c8c247ef8b761fba41fc38310d918c638486309073) (ReplayFast.packedGroup 6 0x126c79c801907da033479983fb07de0fdc79f8f351e6e095c83d80430ea611ac2368465257a118432b90910bf20ada3a9c0cd1e660fec79f80791e260fdc79b86a309363ce41f682018b5a12c2066c0791e26006402482011e6e0fc41ff8f351e7e095c83d407987da126c79c80791e6a0fc479b801901f901e603c8dab09363ce43a984f109ee3cf473d80cd01d24b12066c01900f236ac0668043057241ec12c83a88ea7126c79c801907da14a23a6c7810449149e07492b0819b0fb479f909707fe0fec79b8f3308964afa03cc49b1e7200641f680791e7e425c1ff83fb1e6e3ccc1d783cb019a149c966407980f23c24023849b1e7200641f682530ea63ccc959874d00520ebc96880988ea701e47848253008e00641f783f71e6a3cdc83d80ef1c060fbc79a849b1e7200641f685270a511d362ed83ce8d63046c36a452789363ce427884f70d623cf2066c4970a4901e63a6827d019a01e4719875304b2149a3a9c04500320fb483d80991e6a01641f78f0f1e6607743ab40798e9a033424d8f3900320fb43a981dd1e1e016412690251e6601e429647538e9a033413e849b1e7200641f6807706063c7c12c852d00f23ccc3ab902480f3126c79c83f71e6e168479d407780ee01cc03c81ff0efe1d8c3a98759824e003c05b475780e601e41f680550052380c1e7809d0b924b3a3a6cf3f07fe3cdc100c49b1e7200641f680fd8b5a14b2066c49b1e7200641f680cd1e7e425c1ff83fb1e6e3ccc1d787590795033607e8f3307ee3cdc0778e03013a09f403980b70e9a1d5c06640fd84fa01cc03c83ed01fa004404e8e0301de3cdc1f88f35075e0f3c1e585c9086208043bd8751017903f607e849b1e7200641f683cf07a60ebc968cf3507e23cdc3acc4a90a5903f6047827d00e601e41f685c901fa10c405d87510eaa1dec3de820103ba3c3c3ac858109523cdc1f8848b1e6a1a342fc863681fb0fb41e583af1e6a03f41f88e0301de3cda967c20125931dec960c751016d03f615c80b3019603f4250875989363ce400c83ed0a59126e1f98f3500b60fe479983fd1e6e100479f801900e611b470192c10862112c24d8dab204a027412982571e123c4c13e80cd0eb202ea960c3f31e6a0fe479983ed257f0ebc1e5401980323ce41f98f3508023cfc96083f91e660ff479b83ed011a0ebc95f92c9088e3cea960c0191e720fe479983f31e6a0ebc1fe8f3708023cfc04983ed10aa4b041e552cd88da380a965c11902814b26258862707994afe00c8f3907f23ccc1f98f35075e0ff479b83ed092e0f2a00cc07907da057c0b481631cf63c7c7198019257e3cdc1f883f707fe3cd47998f3f10aa0f9c2fc85eb1e1e0cc41e785c90bb63c2418181dd04064b1e11387810eed4b0e3bf8762a57f16b400c8522a30f0cc40ee82268eb3452c3ac4019811a148495f815f1cf6058c719810102d23c7c04992c31e66461c79b8019212e13c42368f3d258b071470140198932136c03b807907da4b0431b86391e6a17ac2e485db1e120c0c093875b0ec21f1c3be83df0032080a8c3c41f25863ccc0af8e7b00fe021c04983ed195232ac1f883ff1e6a3cfc27684f509e20ebc1f48f3d0bb2424431b86d5230e198c05581f1006e046c0dd8ee0a587024c1f683fb07de0fdc79f8f351e6e4b061f484990c6d4afe1f692c1257e41f479b52bf87da0fc41fb92bf1e694b061f68f3f212e0fec95fc3e507963cca066c09d01994af679e85a1088e3ccc1f78f3508da380c95e815f0d614af67018f3d07da149427b86b1838a39ea2ecc5d9079d1aa635486b125771c64825835ea573093c10c50cda19a1c3295bc251042d4ad62ae90a2a04b012481252b38bb60f4a958c0a501914abe20f92ad8aaa4772955c7fd0e014aa636f85130ab613927f2cfed1fca161c79652a78c761c62952c74b10a134d68ae85ce892335142c18d348917122c0398490a5470ff46c147dd8f6a1f72950cd6d19d617b46c8529f8e861ed43124fab9e323ebc2c48faaa53b46e4388529b8aaa116242ac40310a94a463fe8872908707740ff428d851a085a2bacc49060a336a172c2e50aa606042ba83890dce409c438911f2522210c92c918505b618f45a384b510894a462bb82e49087210c386457585ca15d42a98b710cea06042a88577252247dc3f5529982b604fa94bc1b71c054a5616d922ca5270dd417981408aeb15ec2ba52818a1e4a0487b5291978e48945cb528f896a4912946c50f0b194a2e33889fea513106c21d52878db61c6a942c877204d45360708495229a02ea941c11502794a062c687e9101949fe35586450a6149f616d833ea4f749b483152798db64962936c809100e209c43b926ca4ef409c0c052758dea0fa42fd527383fa1742938c2db108d49be0b99028a4db0e1c38e871b0c8e1ab41b3526b896e47ea934c6dd108d499e0d1905ca4cb098414b526384c20aca930c2610cc5497e0b98364a4bb07f4183522f8cea48ba533c66f0cee28aa4ffc3c10ba5210e33a8a6705d6199433a866f0cee27fc5b18213108548f617083832479496e8758662a4b31c3485d871aa4af1bd436a5255892e494e20f91eaa4a31b5c2f0524f8c9214c2926c0a5006d0b962c982e4a4971a2c916887320dd49261c68962a48f1b9c3708bdc8aeb15d41725245826a490e28884e6a483))) (q (q (ReplayFast.packedGroup 6 0x14c3ab4313803e009404c401d803a008c04c430d86260c3436a4759a2961d62a08c3b10799503e22983caa0fb104c2d3907c862b096431a430f825a0c3c18a86d4a81b17f442a540b8822057c2798524a6b7176c1e64247848e4d6aa04c08f012e032401783caa80f0eac2f683d88177027421980baa80b057c94152b1808603c404c444f889e4ac2100c4110401500e36f84b50e0621443f484e8a1eb15f487a540187660f42238c4710cc50a7e14f8662a7ff040c1818126a7fb09f405d53fb80a21d0e3a187a5069d4fe63c28226a7ef04548a953f58466077410140058f820c8c00283d6a0db03ec83653f389c231ca9f8cbfd0b122ffa9f7cd530b1235329f6cd910b0a366a9f5c0a921a54fa6647858919154f7632d93dca7cf34549f2c5891a314f8e9e08cc91a160c1461953e181ae30829efc3ed277e4ee29eec29925720a5a9edc69319614f66615815119694f5e21980e101794f56180814f024d4f4e2e193d307822dbc5b5c60516d54f4e308860707822da2547c5c10b862a2c547860b15194eee08f90d2a7734ee46b483f71b05459e9dd916719b54f4618288428d431a8431753cf82aa053462053cd8cb6170c2e393cba12608ba9e4c04700860a629e3c3230dfa1e8c1a953c5813e02da95cc5c10b8e4ae29e1c1630a5938ce2e085c3172a38cc5c6539fa73e2a529e0d3c1186e0bfc61653c186020c0c66653bf8b4e425a9decd330b1234e29ddc23f047233129dcc3ff07f635829dbc0dd01ca2ff29dac7450e821d443acc75d0eb14ece22983d0a7632e445c6860b17154ebe32c8476a75b0c449bc53ab9b0616246c853a98d2621ba9d3d3a71a0e08d467853a7848608e466e5385880e4e129d2d3a5196a32fc2c18cb0a74b4e946ba85851afd4e962c485871b194e8e620858918794e860b484070a592e462e085c317122e4c3088b90a5d7199c9754c399872133c6a5539f8c0a2a629bcc5c10b8e4de29cecd1d0dfa361a9cdd39b176e18445df539b8c0e182c5dc53998b9a32b29cbc0e310dd4e5636186cf0a0e11ac2825393882a18d29c8ccbb271f35ec2c48d86a71b193429b538b8b82171c1298218a31719c41e0918aa26b156c89a53898b8217141e753878f6a1d0a9c2c5c30b8a13c41f55383888e102c1e65381866231329bbc04526ed4dfe20580f5089612c29beccc90b9a344284bc0f5212d1e463c882bea6f70c64157537984a208626b8cd711b1a13846375377821e029c869537582f605dc01b53738d121b6c38c523b8dae48ea9b8c5670aba2c229b7cb070ac22c529b6c7430f4a421a9b5c65705654da618c935b0d0217829b3c15f09ee4d962038528933b1bf42e6899ca6c70ebc1e75361a5ce04ea27fc42908f513ee27d84ff0da94d7e9738140a6bb092c11750a582b242929adc1e704294aa625e92a8a6b3086418c82530bf909be178826f20814d5e2f482530bc14d5633f83c90bd137266e48f6f04fa3e8a9a9c67b094e0f1422e53518d4a0ea2811c17d0aa6408a82bc5150db6415c2c6534f8846153c2a448158da620529a6c66104de09c4318496592ca21ca988c3c126214d2e3738718a693107c24c91eaa68f108c2a253458a2a44da9a1c8510e054d068e88716a67f070c700533da15214da99dc70d23721bfa99cc2db0dda1d2a99bc5790e494cd61ea848108ed4cce0ae813ea663205c42f532f90ce202c34a48158a9a10bc40a532d897e14028afd15f09d54cae1f486f50a01207e372881ea2ab1d148aa53298c161bfa993c6110dfd42362e1908ca64b21cc3fe86fea64715bc87153218e9e02da98fc0df057e02dc8a5878aa5f34be437f531d8e32191c1af531b8f321ff44238309099a1c0a98cc6fd09a14c5e9488718a62b45944025313a61e10ea988c5cf086a4c3e3ea8820a61b094c10e530b881e0f4a984c2db0e954c1e12f835ea60b180c981c2b90d2d4bae34486db0c224bac38c5301892e443297fc6c706354bc69788874907b084c34082929037206c41e52aba55621ca97ec6110ba24be438052fb8c22173a97cc81b10a54bde177812906394bd609582cea5e70a6c14b820704ce00da978c80b0d2d475e13291d6a5df0de43875057a0ae1c5a976d0c70e2d48ee340923aa5d7431c34a52e9a0722efa973c119022e1b52972c41f1e254b8e134822d055d4b8696a873688c7118c32a845a888b115c2228662802f005c1e152df85e209bc1b952dd824e0d3c3d28762844b17b411252db8d02178a96cc15d04960d623c3c5ed044a0f743db8786a5af0f3c1e5867f21194b563c08222a5a700ec07087368893175422483cc8bef17dc27a83eaa5a3195c330845ea59f0c4409652cd8dae17a2962c7b70ed53b3e029804f1d9d4afe3a68776a57b024c295526181f612c2866c08d0a55425e22684b0a123154c9034f338a2a143c5074f138d064982719c605172536ae33490cc8eaf0fd43a247538caa1984149449b86aa0ea2232c159019b043409d407982a20404270813680330fb403c8f13019a03ec79b83f107ee3cd479983af0796126c79c80190ea61644232475387da01e478980cd01f63cdc1fb8f3307fe3cfc1f88f35075e1d4c079841f08bd1d4e2ea83ce803301e478980cd01f63cdc1f88f3509363ce400c83ed08ca13c4292446580f23c4c06680fb01da45ca066c0791e26) (ReplayFast.packedGroup 6 0x49c2a71c6f50bf9538607980c8a9bf081c14c54dd9d0207147024e019c0239e40e28f309d53381c74181c51e95110622081af0356385a708ce111d51536e10681129d533c9473b81c51bfd38467088ea90366379aa6cc555018e06826eece251c7207146ee54d78c161a5a7cdc49708f53a667cd81af1d314d361358370a0ab4d3440a837288ab1b5c82a44438886115433151bb878246eca6ac4b729a94bf633392fca9ab106c29b433f867e1e7442854d390361a5aa68c74b103146ee98a85d2866b12dc2dc83c106693e561d8866286730ec41e8433588363b147ca853706720cd48dd54cf8cce184425b83c10836173c98a8536a99b06840798fe0a0ab19fc2f090550bc5532e1058036a9930ec41e554c78dbe144438154c582c604b25e7c611179d527ea4f8544979f182c5e74fc59f9639342678fc4a98712dc29b54c1a84e17842049356a97f4284a5ed1530a1552ee31b85e2a6af4d5c31b85e0a97352cc04b840f042a178aa5bc46308be012486d44c9805e1322a5ac4b7108941561059054a96717a49ab8214a5ff1adc97f51ef84c647baa58d1651016174413d8696a60b0abc98285fca95f4ccc09f94ad82b20c72a55c1f5295319bc2e850df8da60bbc86f854ca94f15442a3d4a526ea151c2a484c7085e00daa52c4c5085a1512a51c423018e1a0c230520f8836483c8fa54a1840e07caa4fc6cf0cc541ce17591ae895312a4839549ba9361b4c2a250a38ad605cc851549d82261d4c148818b0a95526e2a485450d7a131418d820726e905fe387912d02fd52668248366a92f19f41328292a92b1844a49d2ab26e54bc6344866726e61844978549184c20b1c33e82af06320a4aa3ac4af10be191ca3a548f84c2523633e8662a26315ac0b9871d0e36191c32286ab22614abe24b92aea9171c3c85d9026a91315448e754878c22520a991c67d0852423a8e8c4bf264546a620d91a8895f474438c44ad895a12baa42c6690db64dcc308887510e621c48b287fd223e174438082ff0e1d4c1e16e8377260d520e1a386e10e0151e62e1925aa29f16ec8a754038cd251e2187c161061d00160298004a79b19449e652dd829e4b72922c6ed24890ed602d83b4a6e31444a01536fa6e24dba354c6430d514a3e376928ea8f70b84a3d534b8d124d2a8a3c057228d4ffe0a793fea7fb037c9fe540787f6501a05dc0db01754f4611993d0844b08e411242e58ab20b92a40c565204d48f62b5923ca3631b748d841e58b7e07921d6c5bd075950de0af9436a4a3094c9284eb984a63ae2224c4130891504e0b39412889f03a4227541782b2505aa05c59728154d6e207935aa8670934a1950f58de643d2421c23310854d4e2109352a5f7199c97d53dd8ca24f72967c161259d0a36127828ca45f19a49174a678cd2299a419c6e3106520c63718830a6c7100c9b1547f881a4e22a3ec6f10e49483636b920ca137011c84d547b84be0e141af4e11835606bc7085479a16e4d2aa35c2ef28d551de86d88cf02ea0dca789cf1308860a52469c0c70b82108c42484610cc605dc0bd83c911a551d6834835ea6ab1b5c109881d26aa099c131803705de04a41905473a84e17ea95dc63b0c824aeaa38c4150a5944fe12a913ea8df093c10a546d88261a8ca2fc2570c7150de27c813ca81f0ff40738736a56710442945251881e50da8e4c04f02961d1283ec21524a2085a836c40f25653ae62ed82189d5b055c3a244ed8cfa1a9a055c0ab1d5a0fe475983f71d6216b40558ead07f23acc1f6852d01563ab41fb8eb107f23acc0b38e7907de13b47574eb5a39218ba62ec1670bb316bc29640ab81563abc1f88eb107e63acc2d685d88bef1e3c3b945d981563abc1fa8eb907e23ac41f98eb307da176475a920b20f917660558eaf07e23ac4223844b07e63acc1f6852d02c61762055c3ed075e02ac1e584471d6917660b381a089e3112ca1340af84ae41b2056c0af015a198a276c46b08da110675b81b31bd102ae055942683e316c429640ab87da0ebc055940f1d6902ae1d783ed1d620ff475983ff1d721764024945f0882114405585a30a4502ae1fe8eb307da0ffc75c85f718ba316c27684f10daa3adc14d8e79036637a4055811d03523992055c05b0cc607c40558036a8bf0ebc1f68c5d18b6517aa35c2ed006d51a620f867b0cc5519e33a841b0869451e0ad9146a8cb46bc847946382f205d486954618a2a1c0c35584d0a8bf517c1e550cd8122433241ac5bb0d0e20d2a2fd2d125ad51761c8826b074e0acaa2dc39f0e4921e643c906ea413482422f445b88b6117c33f9362a8b3219c8b285d2a8af12fc2bc8544a8ab0b3415954538cd24bbaa28c323289f1fe428e544d8796509c1d88476a89703948aa5449a2965082a23c60706a5511622583ca8d6317f41f5411d823a1ac2a21c09d01aa02e2a20c407013150fe0299154a87b1edc03d543b886202e2a1cc1150331169604f9422853716940b3852c85230a4432b829aa58b04dc96283daa86f176c31a543582d20d62a19c5f9045d50c61d583d6a85f103c1e7542d88120faaa15c169082a14a2a14c7c707b6136c09f5427875e100c1e55425881a1492a11c0e1086602e2a10c09f0171507e379857d0e4950761f883d6a837096404c54198ede074aa0bc10d02795056129907aa82710442d7852a8eaf)) (q (ReplayFast.packedGroup 6 0x4196832881eaab71c5c43995af10e14a9625a92a4aa9b12d4aae55478ffa1f8c26c95470dfd54fe3a587e110a2556aa91c387260d533e338954ca5fb2dfca9f8bb6a3130e1c9b9502f8cd6106c25b94cf23124bf40b6952290d741a440c48278e1219ec13647ad82e640bc3d68827100e21acb05c70f0c7e530ab04c2cd0569581e2bf8ffeac0b57041b35603896e49b2b00d05303124142affc55320a54d1e2a99346a54f4a9c38655fd961251d4537434d8a360d34381442f82f610bc2a655fb8c0e20caafcc7fd23a749d48e9932aabef19f414b55f58d1617d2ad3d5a7165157ce16283a8abcb2e8c53c86db28eb0e1c1bc82dd257651d497755d98ab21392a2bc5052742142a82ec86510be435482e947d0ab213945ba95e52051417643287ed10ce1ce4aec95e320b94756211945689cb1b7c28884b50fda1ff427291d5109943ce305952921e61a5aaf8c57b28f9528e2a994a2abdf0dec8d055eda98e0c0469b55eb8c3a4b72af4c2dd24664bbaaf3d0a9205157960b98b08abc7156439255e1aaa22192920d06924bd4176920952f20ba2e02920cbbf17061b7492054bb833606840538182a9730854a5c94baabbf060c0cc55dd94ce1c32aedc6bb0b82426c18d55d9973e54bc5ce55d782fa46ba98cc261206d4b4643287e310ce459456192d115b612d498c55d590e643fa985d30b07a6102c35355d38ce227faae8c6f30da9573e12f817ea5a32b0c9689184a99753a4a6555cd881611daae5c55924b1572625f85790a99571e0be9050ab8b011c0228320ab8715ec39253378de64cdaae0c16d20a127fe1a183c10f8a1f8c4ff885d03ea1bf4089812109b156fe2dc8b56ab7b21a48c255bb94f22b3c8c295b9aa6a2192a7fd0cf22ca16e433894ff21b156de3139274ab6b189ca39d4730bc149b60b9856b24da14caad9c56d16e955b6ab684d6ab63107c88955af908e438492755ad89321a9aad5d34915b956a62b391ecab4f4dbcad055a5a05a4dcaad1c6890cd212ba3d5c7ab2b451ad635486b5108e209cad1c8732639540e874950310e11aa632586a8ab432c549358b28ab3f2c54594959d8db6566e2b591ecab3352840f394f4ab2f031c0ce55958cf601240219580ab2702b40c155918e0e444aac7c17d2441563698d8864ab174d545cd55898aa6277447688eb11a62b6a82ec5110dbe4172ac3c5111fa909b621185532406448c26284c704da198aac2c2eb2add542e42f90d510ca1f8c43390cf096e53541e0816d2a164a22ac1ce1b1d7e06ac79d5581893255fe20f845caafb0b1c1309100aaf7126420f91dcaaf3102c1e9557781660a42abac70d23ea19d45ab557382e65352ab0cafb164255cc1e09560aae747d459050fb896e438488f90fb0a6d55c6a7a8460aadf0e4c8cf53098dc24c22952c6df254a2132ab6c1f502420c82ab5c48108f955a62ac947ca9d3012402385e8a997532ca7455678c0649d28a2c7e30ffa1c1438186030d5645142f055658522065c08950ad896e42b2a80c4c724053ca625a95009b5336a479584331e51490e25a9242aac7108c22f556190ca1f8c26852d1a5a22192aafc17d04d648fa968c7fd298d47860fa91e0879f155406392d1079d4c6642e83c126310eee09383bb09ad49a62dd9268aabb1444aadc84d2a8e1342aacc7e30b7221741e088470df2134227dc05b22fe13ec08f5557a15247d2252c45f094a1182aaac6590da944ce1709132a1bf0bb486f55538aa21522956c59d2559554625a86e8a26712d4899554f890216d2aa6c1f513fd552eaa585930b3e3cbaaa5cf310b563fbaaa4c3ff0e89551e30195458772178261ccc391aa554961e09524aa3f16d40cd850d2a3d550e37f84cb25f5550602c805b0c01535e34394d6aa7f182c426553da6aa2dbaa9dd5352a73219438855358dc254d2a9bc41b087154d616d931aaa6705f48395531a9aa06a4888552f8d0e182c36e85f0a65b1bcc996552d8206049aa95c03d0082135aa94c60b0dba1c02a93c6d70bcd1ba62dd86e88a9310a42b8854884db09b41348036a9a719aca69885caa4b135c9449523824202cc0cc468f878216e420d866b22ca433c327885d0d1e10d2a90c42f085a51ac01b82070635543e211950eaa3f0484269551d899e3d1aa8dc0c725a24402987d30f2511546625f86d4aa2f00d41e494b2aa2b05b41b2549f885215c42a38269293d544e29b864d06c554461e092faaa1f125c2b88476909b1b7c426550d812a024c31c52fd87824c4c97d466d8cda07f430892fd0ba21ab43cd518987824bec8c484d69037206c34a550b89ae02cc090819eaa131eac29b95078c92211aa82c4b702e653eca6a46e98dd2211aa81c5bb0dba52d2a50c2ed2941540628884d2a9ff097432754fd821e04b2a7dc8031012211c413864b06cd53e620683caa9ef0544a2843cf8d061554063881d279206740cf8213040e16cc09492ad08c6108486d8083079d528613194a0a9eb195433082989f37107c7cd4f958772118a789c2611f2a1a0c13085c1241a084c7894f958b821a049068f9529d553ce134822d03e5116e231840308b513262648182a9e3011c0218290a9df087c2fe54e9a59a53a42f154ed876653a2921c6df2485129625283cea9d7483491d94e9881e0f2aa73c129030553960198182a10719ec84152718dc2) (q (ReplayFast.packedGroup 6 0x2e1c3978385059a2614448d5ef230a224451349858d1a144425a8385130e261417086e110ce21943c487ed0ffa211ca63884d0b72192c31e8cfd065a0d2c1a483470c062ef42748a89247619e41fa86d7144e469c2f1837b01be07d41444979a66e1f661c186e9870e2b8a192c6e90e5204cc3748325162a2a94370905d12f10c963838aa50dc24cdc2918b09096a14443948b2513da170ca3e86f10ab204d492287eb0fd22144a63884d068e0c943088a55108a2c8463386d726bd1ba6552813307122ca2099c6e9170204cc3948b250cd21f644f6c66916122c8c3058975909a24368fb88528fb32c24a3e86f10ab21394245c8650e1904ce5c085230dd22c242888d5312ea1c2439784290266523c4f641338dd22a945c0852316122ca42888d51096a19dcb078b590dd22a945c0852316122ca4397851112ea29543ec848b01fe04cc0a08ebc8fb312d457d91852ac2219433c86270dae1f8c2f083b9232d122e214868d0a222a94486890f0e1210c433d85530932423422c8ff50772122c3ec875f25fa21cc87f855904d2151a97ec511096a1f8c3fe84d5298e0d2c0934b818dd225d45c0941f254b1cbc5948b57164643a4438911f230a2bec89ec5532af52e06374897513da4cdc5948b8116ae25d25c0c67716b343b459148eb8d12500a3bad5c110711ba64ba87750e5e23ac370913d0e124bec37485c316b22e045dfc67d26312e062918a072c3e4a925acc7750e5e44f447586e916af12fc2bb961b20a122469158b5e8dd31b844488bbf0dd22f0c5ac8b808dd31b8497d8891177e4a9416986e90aa62d5c33a918521da2194aa88b868dd31b8497d8891177e4a942918ffd0dd2144433a90ed170d4a965138a0716b312d4b0948918dc222445e190530aa62d648c2885f205a41a438c86472c09224697d84bf11220b4c370870920a6154c5ab8675230a43b44339165234a2ef42e0948f04c21d4c936d077055d2d5e5af90ed257619bc1bc8b5715be298a448ca271442439c44846e9a4562d7c5a090e9096a1ba443948918e12289c4498891144227ec345920302da05ec0bb883921a60974841477591d644f439495f125f61dd4370941f177e49b42a992a516b22e048c284b524654a9699686690c161a1c38692a51b56219c4328b41057245943fe951129064bf456f8a6ea65b2d6c5c195e1230949b62918fd71ffa0de42888b83170229bc30586871b56400c15c862f15bf098441e4775944619a4386886515be2884a3e85590af21dd256fd551266e281a3bac5230eea281a475d13d0e124bec4ee8adf15c61cbc33e88eb15ba170c98c48eb8db623ac8768a4506f24aea56fc72915be19a4386886710ca1ce43fe932d15ba1b74936513d85c20b7452287092a062b8c39788eb15ba170ca85870d10be41a4214948f13ba0dec89e816d20a2148cac38ac2aa171c2433286750cde19dcac48ab491d743b44758675156923ae47688eb21d221d44389165223e57bc4ee80c726aa20bc56d81f50c0e52a2a81c2e10d5a4e363948adf0cd21c3443388650e721ff49368add265b51f437885792bb22b0a936c60b0d0e21342f786ff15860f54286857926592efe29185bb1aa214445c04bb9a71a0d9a4bad26d0dc225d43978a85177212dca8595a11652569c2ac95032c262c8c5df8d56aa171cbc370950b2ad1562e0ce816d107155a625b906b06f22a248f695032c2615642b38a831aae2efc537550b8e5e1b84a85555b90c2556c4398643108d542e25b92fb2a160b4ca7895690b7218f43218d570e1a155c42f80c7205a20bc38c8213177955a6b098847131221948fa9185177a4d545af550b896e289c8f695032c2615642b38a211aae281c5dfd3490aad2ee654286e1162a2e8c97d8a13176e29e41a383790f563494a9a4bb78cfa0b4c5db870d10ce217c8b290cf205a1c64322922b04c22d3441e90d917352ede4ae895f0cea19bcac58b4c950b0b8416d95a1162a2ca4ad38a550ab225ec876870d16464d2493a8afb0aae189ca858b2092f7243448786750cde19dc57d8b2126aa27b24bad26d0dc21ca482e95b912f225d425b906b06f22a14334870d10ca217c93490d52bd62a0a4bcc4b7164a19a4386886510be211c93490d50c922c8cab4853092eb1b8425b92fb12f219a4386886510be211c93490d50b72355caf58557176e28844ba897726a925e625b8a2312f2219442f926921aa57ac5df497992f225ec8fa918517724d545ad561f8a223542adcd05d0dc22c545cf86692c3e29e41a3837925de3494adc561f973e19a438688652c3e211c25a941f16e9550e3089542ac3f355cb0f8556a5f7097c1bd95ef225a0d7a97cc61125f24beab0fc95d12be16e46928b9b06f64d54509505d85c22c94334870d10ca1ff482e94c7283e2c2282ec2e1164a19a438688670e720c9c194952f16461bc4a0f905ca4db2b3c55284b705ce49b457142e7896e1ca456f86690e1a219442f87e30ffa4354af58add24d254a416e82e6abd712dca3e855902e614ca173c4b705ce507c5618511109a57ac269561da0960d9ab0dc6f507d24cacb0cd3f70a15585e3238366ac2b15ac41f5613908a211c4388865254d584619294c6ac1f411cb06d30910bd1dd61708511096a1b841c192451aa21dd2a7dc38305c205cca7d55af8c1617baaaec6db106d) (ReplayFast.packedGroup 6 0x1b5caa248ed91da243a4f6c89115c61b6c099838113da2ad433a90ed16ae2b724f6caa515c60e044f6885f205a1c6c87485592b5549f61a3927ca49f1b5ca65513d8ffa16e489e5233a57612ba917c85f0c8e41a42845223857252ac14951bd8242044a89ed543108d1eae2e187aaa1731bd4a394d578dc214442b49222912322441c68132902b572c40a4bb985c205cca7d950917712ede0608454973f045c0a04b4d8ab24a3a511c709085215dc8289037055609a423f83e526e9284e1bd95ce907f15a441f489191220e440994a0784265592448ca071426224437081330702567c170922b144623ac54284b7173d2a16b09863d0c8642e2509c133070222445428a070dc2567c9158a1314472e8ca828b5e94271b84b0a813307022edcaf24a0782660e045a68a13140e0b8497d88eb1445284e099838111222a140998381169a1b84acf961525f6284a19fc33f298d2ef6173856d0fda5752448c133072222425ced56529392d6e1a3837925de05fc432864b2a6925ee334870d121a219c43291650ffa550a449d18522ba5442448c97b11261c24099838104c248ac89e8b5b178e2d7c448886722ca54445de85c10d0240da5adc13307021b845ad8b9d1aae46f438d856d17052d6e099838116b646f6099838111d52d6e5ad867521da2d5c974513d9652281e4758b2492f704cc1c0889312f6281c1c88b4ca1df1bc4a774a21828243e4a804a078dc204cc1c090ef05c24bec5038a21144543be3708b09164a2886173856d21de20da4bdc133072204cc1c08893169a57fc9178a2092bb1844a58489392f6224c4ae8729227945b61318eb8a27b04cc1c0957d173a2e1c5448b29217b0de48994b9d8dc204cc1c090bd0dc251d489e91bd173942f657d8b090cea2a0e2b6925892bb1ca444982d30cfa25ec130957d052607d44ae82e1150622445448865068e0de45bac799060d2a0e370813307022a0a354c3790d512a0ea3a8a630cea43b45ab8a8292bb04cc1c092a4912725ec0998381217a224c4ae918510ca1fb45ba913d8dc20b9cafe489382660e04449890ea17b0e04aff895d0cea2dd4510d0ed16ae2882487c5532b2a243a789c6d71fe9355e370887310e21ff488f918516822bec25a884d05c2180c423923b2b7d2e6e2a9959692f71c244bd8b9b227a1ca4169867d16522d7c44882611e26219c1498bbd22ca533a5cdc97b02660e045bac729169b2ca43368a2692f71c24370813307020b344bd82611e2619f4abe916d052e0a4c8bd9575017e081c42f902d0e3615642a3818f085218c24bdc381112625ec4ae867524b243b42b68a2116ae2c243368a0694432c8c3368a2092f70e042a9897b0d7a1b4cae2890e92f7154c21193470ab249643208b5912f5243e33d8709169a09b2449c90f0cda224a5a6c17b02ee19ec211870921a6420c155826926ea126422c89fb875e11e24aecafb13f619b617092fa826719b49ac8a4512ba2b3c25b8b4d0266507c2918ac30a221b7c5ba88650fc61ff417b95ed1e512dd681591850e1a277455a8669249e06025a6c66d15c61b6c4ae959b159d1f66334870c8cdb2d349158133169a099433682c522f653c4a4b855723f20bcc137941f21d61f6485e95748fb31f6443287fd0fda19b437081332ade0db416c8559108e26146ab897916e92d36099866d292e2d342ab935f26b20db488a855902da48bc386886510be43548148a7914260d1c919837d0d5e54d25a6d49726be4d64099826f0cda55bc1b691150d7e1b1c179855902da05e45a6932d2bba219442f87fd21aa40a453c94871735525e099866d02fa0dbc36395c2a71b095484f535f8e5219b29acd24902654cb65cf95e72bb94bf687084b70a6e1924a5a524f85a64412919c37d208e34f4b06490d8b7248cc8fa466da49e2434099924915120d1c88a816d0cda2d7c92bd18521525352336c13323be1b1c35f911502ea05e41379249151248ac92b8b4d144e2f1c5de837d0cd92d36915867f2a2e2d34a749541006d495e09991df0da209bc13582cd22f609ac385867b2b2a51dc889524f921a1b84acd51f787ca0eda5a6c67f29d252e4a8b8081006d257e2968506921b1cbc099870b121a257c2e0867912ba2dd49248a79068e531c429911f230a56c45a6495f826625745cd8b750fb216e49248a79068e4c2442894c692bb449c099490d82661cbc486867923ee257413591df059a0abc35f86c72b6a208a4aec6790b8225744af870b20ba467a8fbd5c702652e768c28a62921b04cc397919f02660bacae38b9b14f224342dc83470cf619f45a68a1306fa56ea486c13305d62e6c53c834723ee19bc5ce890d236147de5cd85b902660bac53c86c704de4d648fb8b4d2b760df450982d3292d47de36395410da61b44385920512ba417646791129feb1444a9f4d53858a2b7a67ec0b308712e0636d96148f5712fc92b46a9868e0e1417086db0f561aa4a9a4b59870a0b842a2854b0ab205b4590d61d0e3520963cf833c8fb312dc25a8b748dd3182c37088250ffa54bc1958700864b057ca3842e78ada4a3a099c133064a1ba43ec8b2105ce2b3a590c13307060c924c2c86510be211c86a924e92f31b8428894c7065a139a374c9790dd20e0c56186df27191ba64c286e8962b084483e49edabde46144ee922b156926164bc8523070a))))) (q (q (q (ReplayFast.packedGroup 6 0x4bd498c86d70a2a551c37f81210c0617842298199039a159482b488f911e1b84214896893f310a492a488f911e1dd495282e3070a1b844fe88eb2466285c33a928f13f1285e968925921da158450b95b7140927f644787751f2a0de495282e3070a1b845ac8bbd0cea19bc4fe4bbda5a21c344fc8a15176f44c4432488f8dc2223c2118969870a0b844b4488f8eea4a9417183850dc22ef433f932d0dae53a455292a70c8218ec41c871902da21cc9ac888f0a2a4514aa386ff0686048430192f7176e067a9acc2e30eea1b8495292a70c7619040b98838a46748cc50c52a7870a23ac968870d1432217c81692a6a65b3e541bc92a526334a3c4e34bbd8eea4a941718bbd0cde4bd69478a14977b1b841c282e3254a1dd45de92d1216e4a9e1c2886121d215642b08a17269228125acc9cb16b2271a5ded2a5177a299c85b5255950a12cc92c870d0ab2217c2a6902d20d24d625acc66f25a125a654284b316b2151432095ca8eeb1dd434085c112d21c2498c4b81a3b6162a552c85310a2447c81692a692d325a417185812456155a4b4c2e3070a1b8499687751aa648ac4b48f9506f20e1437082e1150a12d48298a5e92d31dd45528f9506f22e044b48d5314c125a634080c725ea1b5c10994e9105e25a49aa522f86ae48ba898c7fd24a91dd6171877523ea44c442f53598e3205b4b0b477585c60e143708775265b19d497c477585c616041c286e105c24cb4542922b0aae12d45a193590c8218ec3ba5359a1da2d5c5b0532d97022a9417183850dc20b8428a8a85096a4cb45a7905316854cb61708385150a12cc063932d24b2476c2c686410c760734ac5532d8ab24d1cabd8ba6a65310a42a652f98aca496297ad57b14f54b462ae9258a06f1c2481b52bf8e1210a481b854b02ee434a95dc13513890b8e5c0835b05c54a961bd8f94940f48ec109920d0c06103c380834302264bd4503528f8dc248ca92ac51513fe1c0a898d02d226148ce170855d096e556a82cc5390c9a4162917c09906b2030c1098290a40f098414951318aca2182825c71f209644c2879c261058e0aba817c6450a713e563708b4c99fb077495f8202977b0e149b988610aba28625d6c3e90a152d36170838525761c3c917923295c70984158497988e6198a412c08f011a0d62354c18529b602621e7d09f03410b8e38a81330e5a0b8c1c28825079e23ac2448b78879f1cb41e78aa50d5229ea1e7caa503b61cb4170838525f6286437083cf255e2d4433a9185150a43b443284b32bf22eb21e7c2e1070a4bec50c85590b2616744308871223e46145a8868329b20f3c56194e6904b1c5417181330e5a2b3c4128979154b0e144754979870a1aa44bc482582661c541718acf070a122439688eb0aa20b841c292fb0dc225244a58a0d154a5294a5394a1040e098c10f881d168e53ac33a9185171621944ff8824954b0b841c292fb141a15442ac859d10c2481c4388b470c87447c8c242e78ae64952171c2e702661cb41718643163e2cec58986690e1a21943f68d568c871b84acd8b0709130e245de42e382661cb41718389167619a438688650dd22cdc37a86690e1a21943fe86e10ae63e541f494830dfe1c0452e850d06864cac43690a10a061af4a5642e385ce04cc5528b1f02661cb459d81db05c50eeea8f819d090233f2171c6690e1a217c86a8ae3160a53540b691110ab240bc59886e1096e0b8c43287fd124a2484491891f2a6205c40b781bb1f2a520c37f870114ba146428d834306921b5c5a692f70b4e0eec32186870e962cdc16c91eb0636082c87543bb8cd21c3443287e310ce202c6d586950912503c19187310ec20eea171c5bf05c61d2a7cac6030c1649d459b4b4d83363a0c094812b02752b8e334870d10ca1ff437085550ae6107c24b85b523d614349948b36954b1cb437088eb15492b7637f86950a1a553a561c0c1084a117a4f6c67f21b627b401b4aa5ab362c6a173c13311da0b9a19fc6e1068e0b6c19f4979977a29ca476c17d2aa512a634390f285cf04cc396855103b60b9c1c084a907122cec4908b05230a219c43291650fc61fb43fe951116622b3c58984b51e52531c4bc812106860d1c2ac83a914ba5294a7594cc8953154439686e123a228841c48b3b12422494589851111da4d3c9a394a70d7a1b4c5528343068e12a452e4aa5a3a22c4c09a937107aa543a476c1350a2212d437085590b324a3c63387eb0fd22114428961085cf04cc2a8872d11da0e6455282e7167624844928b05230a219c43291650fc61fb43fe951116622b0c58994c71e520d1c0908a5d0226082c5a6854695872b3c09942e78e5a0b9a552c8ed073204cc2a8872d0dc247449158aa5167624844928b1313ea12d42888571269e4d1ca5386bd0da612a452e834706fa3424b0744a9924a248418e831b031604ac1058205166212a47ca92f891db04cc2a888ed20a62c4c28881351ffa486475f48ed8e5a2b0c173c8ed26e621c488f88730fda0b9c567918515ed2b3e2a8905291db2c0433a90ed16662d5c4764ac38e5a2a968e888eb11d927b61e4845891db2ef4587413382660e44476490f897e4d1a476c89115c623b4ace8ace91db04cc1c6889115c61b6c397813307022a944f68ac3096a14444768ab50cea46149688a8521da219433c82dd15ba1f8c522862709a2) (ReplayFast.packedGroup 6 0x1bc41a5c3912b8507960f284b900520f1c3958523069512e60f291c30dc20b8401483c7108a1fac395889118d6211c432870d0cd240ac8c2890d0e522e2c4a58949168e28349aa8a7286cf156447b434b87220e0c6a843498c16181c54641e5805214542f0402985c60f1c1a484b512aa25644d084b9097612cc1b386e105c22edc8e18a7709d22d2c8c2867510ce219442f87890ffa41a438186ff069627fc3018b8f0cf200a436b8a110bc6551c12f837b25f607d4093836506560a243ad809f03ca1cc2274c2e10aa60e0c97d957b14210d2632483670d1a0f1c17186e105c2243450b91c314422c542dd863d0b7a1c3443287e30fda1ff426984d10e061bfc1fd83490c3e1ed41a587cd0ec6049c08083d909d12c5637082e3078e0d9c32482e1121a285c8e18a21108e21948c2870d16ce4a9c3328f1294432d2c5c78a77230a19e436b8865228a551c3f187fd0686048426886ff02260ee4301820b04262c5250bc6e105c2243432483c705c614445a5918510ca2884423464986ce19ec1e386e105c22edc5de8a170b02148c6bc86490aa632e2324d1c305c62ee431e86490e1a219442f87e30ffa4354aa6873f17392ee617186e105c23fd436b8bb914fd35e61b38bb7177a285c6c285531af1361617186e105c2243482c8baa9af30f1c2c085230dc20b8465ccd85108a1fac635c56324892ef617183c706ce2edc17086e112ae256c48691c3171e29dc9aa89a314212ede28a8a178e5a04ca1b3c72f176e0f1c17186e105c20d9c7ca8865177a12d45cb866912f6285a5dec7fd0fda1f8c0ed85510b021b84170890d108e54ac65c8a210a223ca4a63884d09a236140a6834907f616b46bc80e522aa2d6e029804f09d1288631e83c705c6285e5c78a1316b628446a98a7686cf076c5db8551078e0b8c37082e114420d9c25a8b9712ae256c334897b14262d6c5c78a1126aa29da1b3c2e30dc20b844868a1710ca217c42390690c9632e463582e10706068c1b34bb785c60f1c4d086e105c2243484a8f9510ca1ff4423863d17722df45d58511109a470c3018a7f2476284c50e4b9d8dae29fa50bc70d0e2240ac33483791779268625b84b516f90f8e95291f4878f0f8c1e389378af223f222ac3e528d500a64d08028878f4a3c39688910a2a24dc1e3845505c60b848e189d307064bea22ac51508aa4a3c33c83e305c20b4ca788a17254e461442f83832259285ea7887090aa6234a22ac2e3238623721e3d28f126e1cb444883e3097e115401483c7134719dc50943c7a51e19e436b94e90a2a0f8c38482e30dc20b844538a0307064614432885f2a8e451483481210686414c2bb8a16805353ac01483c688ab4a3c396889107c612fc3848423240605b40bd8177134240d433c86d729d2170417186e105c2229c1c184550c06419c331885304ba52624d0c2d3042642e21e3c6790dae53a416994eb241a48ec10983c70c5a48bc5ce4937a51e1cb4448851507c60b8c170893723862a4446e88d90cde47d41c18a1310be44b44e9493791224a3c1f182e30dc20b8449b91850cea219442f913120d2268c4d0896707062d645db4937a51e0f8c17182e1253a2d9c49d89370cde47d41c18a1310be280c896d06916b140d612f837b2bde44b481a52a785c6470c5354bb7945e19bc5db91f4a54b181c883456f8ade12fc2149053265616848f5520b8122482a947d28f0e5d4a76aff83e2a51f2b3c1f15255901e162a919c6870d290f8e7c783e2a20f46e483350b9818e0a427c7c391283d281e38386f30daa142c850815f26c11786395813287c7441c448851505c6281c82c897112de1b8417091c314fe178433d838325f6287416980c726aa440441783e30cc208340ec81d50132129c9a986a7285e11722f0cb550aae19d48c288650ffa44c48338bab0c0619e436b923b2172178c2f08a1d175e41dca13837b1f1d470e370834706f24a7438143e3a20e224428a82e3140e41644b8896f0dc20b845d591f510ca1ff483387030c06181c1a18347175e29fc37a94e30bf60f8c9158a1d21364bec089838102560b5c1d451078e5a281a5dcc6e11771281e17186e120b22ecc3348a0711221c3443287fd2386419a503c2e320b2281c5d986690e1a217c83482e30b722eac4b38b5b143a354c53f4a0785c641645d9866912e225bc37082e112f61c345d5886510be1ff4834910712ce2d6c50e8a0714fd441e17086e105c641645d986690e1a219442387fd10ce202c86781db212a2d549198573220d48ce17186e10dfe470e301860b24ea2eba883c4b30a1a132c2da8481086a191456e932b0c162eba84ac2e320b22ecc334870d10be41a437082e112f62eac4b8896f12ce2d6c50e935514fd41663709057896e2ee23b2c7b90eca049a5dcc38317712ef65de8bd29f2b1c348c2866916e12ef64db89b315364d5451c4bad8ae6441a5acc67d085212fc2bb9051085e05b40bb836721a6097484a4a17863a1b4486f816d0a7e470a1ddc16d077527f637a8bac93f30b1c27649f7831653d24b4c3af0799223e82490e120b120e616386a68eeb1a2434a42e38eea4a941c286e105c2223c54282e30aa627e4320863b0cea20e40b684b520a227da171c88f05c616042ab86e1070a223c55287751f2a0de495282e3254e1904332863b0cde1c6441c887302da)) (q (ReplayFast.packedGroup 6 0x1ec5ab893e965b49245964b778d7a474a585d2490dae2c2c3968b2c9617005c36b86690e1a217c8168b0a969f05b492b4b17a15e481a585d28f26e5005e91780170bc1107620482530c71005e91786d7002e1074585857b22f92c2e20e80170a2a16049178a170dae1af45a78aa7162e2d5c2148523161615342b1813521f23b5a5a7c6b700522b445ab8ac50ac613944328b4e883b145420e855f226d107691780170dae2d3c28a82f50abe217c86a841c969f1c3433491448ecb031c4ff4017a45e1d9442f870d0cd22d3c3b2885f101a1f841ad8515142e48bc17a84b709a62ddc2ac858d0b16053400b47658eca15649178a1716ef0e3ca3e4765a1aa2dda20ec4b7233640c481491110a62203c432841d0b161f8c26884d307ee040c0a6876507852dde50b922f0dae1afc35b838f06de1ca48f9816d2bba40a443284e52b86507c5bb522f8dae48ba968c559166d4aae2ac9346a54f00f402084d8a54b1c342af95e6a53b0f94285528d8db63c4a8dcc6bd248945f65688029162d42be0148ad0974b16342c5815301ca1d0a5a7c6d70e522d3c5d34017a3fa12dc388902b20620dfc40187b30fc61d7c3dd84d309a2049c1fb8016969f563c3918b378d7e1af40be83730cc21532599d1b923092cae33d8a20942f2cac50b86d71666258c58c4b33a2fa1782595ca170dae49241c88b18942f45f40998a1724920e0436d86d70d7a2cac8748871223e461459b8afd2b362ccc58b4b37a23e57bc01491850dae2cdc91589de9657243c0148ae4942f45f4099928d142e567436b896316562c5c8748871223e461457e91d1161612245534a178dae56745d28871223e57bc8c286d7142e2d3c9158a14942f21c488f95ef230a00a436b86bb156e285c4ef4ba58db61af4874871b174a1564857528f870e0e24553528da2fa04cc36b86bd2b3a0e1c90392458ae242ba903d249162d45f68be9245240d49ce85d8710a4d71a9c32a8476a48b14548e186dd0dae48bc34585650e2e476c2c5887310e212043fe911f20ce1c34301866524922cb4921c2cd0d4d48be9248b18a40f1b5c903521390be40b42b28836a2fb1b5c8be920795ca00a48f2d249121d47162798522a2fb14548e186d722f9470e36e86690c164cea8bed249228b1ca4596cb2d00522b9a898c6692a5e4cc43865113a6c611e2871c38915592cde57e8029156d2cd635e8b338ae2438a591c6db2556557258ccaeb00522cc257fd0c70e3109de13b843a93e34e1c3114913a2224c54945490f92262aa4591890f166e159459a89158a2a1b6c8f24913921e2cdc5548b2322262bfc48a8913039e0744599848122621a3433d8b350db63c4c58c84230aa6424422c89f1077240ac43287e30ffa51848ff9066a2632aa4487872e96672aa4591890f166e159459a8b0d8a2a1b6c5c0490f95522c8c8898aff0e522ccc59a86690a2a1c34432885f10d21fb486a873d226245142c585590abe158c58c890f161945165918b350a2a161c8a28b192052068c9218f8f1619455e2be88f6a28b154c2bd9212a2632aa459186690e1a21a439e8b350a2a43f42c68b0d0ab223f2554d145161a44c459a8489155145168898aff23a22c64898856b24d62cd2889d18510be43548898b19222215ac2af8b370e562c8a889d113159e2c34889918510be40b4898856d0dca20dc3968b328fff1a243ff51318e562cda896c40707d5444e8c288690e7a21943f686751646444c586856320be43f42428b33166a1b7c92181ad0e52496459b51139646461442f902d0aee23f459b8565204e2aa287ec563251943c61c49258a16b0b4c880509585a657da842d1a70482090c38050838cea1aac85a9156a0c743f4831871d100e18ec8e25059822a412e0548182a06b104ca0d4ff58b160f54ab54f958ac21b9441b4f8d84d240da789c55d23d9361616d88449af31c746a8d19b10e10a7635b86b90bfa0a748464cfd87d2530265cd275154125d63348974977b1034024805501da44fa1bac2f306e92ee642e83c1261d2ede25b84d096eb411c1be81fd16ea21925cec56922f910e63268438971f180c5b3d4a922ba47d241ec261058e20f25a1c38720952c561198cfc951b1b44aed4a218e16444a50bc7092109284e33f9516941b1c2484147ab8e121eaa505c6e32be927fe33d9580934319cc939495580a24b823c3c2390f0d252601f93fa867f0d5419f4891858a481a3cdc6030c0e17ec5ec45e38ce649cc0fe879a89d3076c2aa80c70d0653640ce810f2b250f1e24c8476867f094c08941e5826a0cfa014c5e303ca12d425b8029078e1b842748a6d0e561ca44488a730cd21c3443287fd20ce182c25c8a708bc70794357834706f254ea274c0290e5622441e385230e5213a44a4857b09d214540f284b500520f1c37089550dae27fc8c2886510be1ff483490670e06180c91d85e3141a182c4d08a0a8bc70b8412f837b25f643c419584b90bc641dc7c649ff89d2154c0f284b500520f1c3708b470cd21c3443287fd20ce182c25c8b4492ab13a42a981e5096a00a41e386e105c225548c2867510ca1ff489890671716182c5c489a18de223da4aacb4712f62d0a4a4c0290e521cac44884e903ca12cc324c57b215513a60f284b5096e0f1c37082e116f219a44bd870d16ee21943fe90670c0648ec5098a048973) (ReplayFast.packedGroup 6 0x449438b871b0c760e1c0fc86b70916243c3fe84e520ce180c65c41f9802e0a1c18b911b10be4354337862329161d9418b81f9002e191c88d4765aabe09ac91f816d20522b5a0fcc1f9050e159400b8287062e446c42f9069205a07de1c381f68c8f217c8168646862f005c337870d10be40b492483170c8f07e41438565204e2ab218bc37b002e19bc386885f205a0c5c0fc82870aca409c4f24317862e07e400b866f050e1c3442f902d10ce433c8b286bb0d7219f4abe948f04c2106486c8565204e2af2311c2870aca07e2143cb2f10ce459418b917d050e28ec00b866f0c46126416984ed0c06173c1dc87648c470c5c5978867219e45948be82871476005c3378b7307824a2c42e836383ea180c16984ed105e1204059843c850f005c337870d062e45f43118b730cf626f44dd80170cde1afc35d86b910ce21943c4864707720d8c4be8bb5096e51a424c841f13fe097422c80b3032e031449f828705120ae40fa86a702260cfc1ab839915ea02641b78629167a2c2c5ed493fa2fa0dec49f497d92fa0d8e32383b910be41a486a831722fa188c5b9867b0d7a27c45da842302da26f44dd90230aa64d1c59e845908c20dec12f836308de061c70a81b11e5d27c60b6867b2986106424c89ff1303063c22c464790ce459400b866f0b9e180c42f90d5062e45f43118b730cf607e435f8981176a157c814849902da05cc3238b3c930345f43118b730d7a48148be80170cde2cf41bd825f02fe2bd24bed17d0c462dcc3eec6bd2405191e1b7839d0d4d188e8be8017078207e42c091d3230a2ed4433886522ca1f8c945919903ea2e6482890530aee05dc0c69133022507e60fc917d24262f220fcc1f92426289457086e724922c9c284c37b169907e60fc957d062d07e618b81f90cfa484c5ae897d13021a3400b85091742106c2b5911113e2201432394fe8a13484c5ae9185242607e435f95d7164e0c5c00b85b910be2b84834838712fe260c37382e10e962d6425a8b8483f3484c5ae91852426289400b8b5d0782487433783170d1a16e44339165219e4a2c42e827703f2188c322841b174214241bd8b27166e2b842ac906e8a13484c00b85b90cde219c5ae83c1144a459494583170d1a2174867827703f2188c20d8ba10c8a217c834921d15c2142483792d1164d188e867864f086a10ec34583ff01c2188c3ee849284ef193413b5227816620ba90ec871223e2cba909c72d062d07de38e871b0c8e07da903c17d0a99474e8fa88650fc6219c86784b7078247f4a33858309a145f63948316907f1bb441f51338d7a1adc1ab813b28ad40e625b83c109ad27c620d84b70ce20f042dc8913222242b4402880322ca433c32787e310ba10ec21a868b09ae08fc1ff80e102a227c2818c6bb0d7251a22b7c3c1261e4a2a1a5c6bd0d6e52f42804317a0620d2c18b856f062e40c41a58bb10d12500c56b4317862e156435e9347062e0d2c2b283170696005c8dc8bc516ba4614433916510ba18145e0856d16ae2e1218bc01723ea0d2c18b868910be40b438b86e70e3a0e1c899456f87020e1c4b18b1c89d7283c9158b4886670e1c84c4317a0720c5c4339165002e217c816917d16de2174301834b224a2f5c43287ed20622ec435b856f172a17ec37284b507aa1c6c48684eb06662bc28bed031166a2ec218bd031176226c44d7918516de522459c95ef062e28da81ccbc506961c5481c51638dca56a2818c34b2c0640c4899d249155940c61a583890696580c4759249167113a6344871c8697458c27480170d7e1adc1a59133096e47d442f90d507221c942ac853302da05cc1b78b268697458c2749031069613a28b1c4e922c60e442af801723ea217c86a84b70a6605cc0b688650fda1afca0f836f1622143c90e8aaca2c7005c8fa88650fda13a435b91632b861c94a0f855916f6489456b5145896a143c8a25163872213a28a2c2e1026a1bb491351338e5613a2857c56922c540c63958ba0965f47d400b4b0b85c248b2274c4e9127f492459e44e9802e2f7435e84e916e60f0449f8bb5230a219c43291650fc62174301860517b649d45cc91970a1e49145e4493f82e6495a274c93f06f628ec1ad801717ba199c4de89bb0d761ae418b8bb502e64a942748bc8933f579c3864317818e1af435d86b90d6e528c9018317212124fe4cf8bdc862f0c5c205830d06ae24fa4cfc0170cce267c5ed8605165e2c2c5b94b2f90ba4574387499f802e199c57a838316162dcc387886722ca267a585caf5134648ac51d499f90ba180c93a8af522662e624cdc4b72a49005e00b86d715d2005c36b899b175249245979057002e1b5c35b86e70dda2f548ab8b8c93371b5c00b9249165e0b841a58bd50dce0e1497d8a2d1336267c13082c5161623ac542885f17a212d48348b5917190d2e35b834a965b1b9cacd4b178dce2d32585d18522022d92354c57b26510c5e2a980c72122528c20586a903420c5c095893f859e0a42354c1d503b21aa200bc0170db62c2c099893f0cd2484c386493f802e2c2c099893f0e1a18ec33286d7165a159436d85150e2e476c2c5887309021ff48338a178c06490a49fc0170db62c2c0998f130dae2c5c00b86db161604cc28a88650ffa1c0c83382450fc64a9c434873d142e1b5c2f586b70aca24542c584e502a603941ff861f0fbe))) (q (q (ReplayFast.packedGroup 6 0xba6395801a850f11ac1db41e190121db40e541718dbe216a0b7c02906f6279a085c1cf03a21d0a00dc01723ea07e40b886e10036191c08588650ffa213418b816f0e5d05c600d88650ffa05c40fc802902161bfc245884d050e47943d19249166d05c6085801b03f221943fe86ff0916191c426816f850e2b341738aee8037191c00b866f0216219c8b285cf077a52a401f81f910ca1ff4426885f21aa1ce418b828705ea1b741f191b10dfe04cc265890d03c2146c3228687136a2e5c8e8841f0ae6125c5d984770a6e0f540b8817302de17cc00d832705d1146e00b81f910ca1ff4085886722ca19bc36e85cf0dfe132c486851b0a1a0f8c09991b1077e21344058739062e0a1c35e86b70be217bc19383d50d721a5449f8b968d7307e436e810b10ce1ce42f888650ffa005c8b291b1161652a414382f51292039c6d58af28c8f005c337810b10ce45942e783bf295221943fe880b0e720a7418b828703f20bd45b8864716da1b74343880123621bfc89e86970d2a0c9c119851b01ce252218bc10b002e0a7400b86b9050e07e43238b6d07c60c5c09943e38dba0f8a18bc1f9050e1ae4382801702160c5c5678b4a862f0c5c42647058d72042c14381f9002e0bd435e86b723ea219c432885f22ca1ce43fe90d510ba52a4426864716aa2d2c5b684b70dba46c493483e30dfe2c2c0f081330a1a15cc28083d50bde17cc3228327044614dc3c1817302de1d2236bc66f1a6a47d235cc4992062198433d810b03f2005c33784bb23ea219c8b289f10b9d12ee24581330cde1c34433886522ca1f8c3fe94a920ce1c140fa86ab068646f426944ad8846153c22c429d895a2172145c86523090a16883870c8217005c14281f9050e0a2c14e864705ea186430b8603096e46141a588650fc654ac085927512b10a7630c86070c2e0bd45b689ad1356042e1e084b70cde461492b886710ca459486787e32ab2519c944903909a2042c070815123010a2e14280170cde07e43038287053a2db41e084bb17861c3443287e30ffa0a2a25dc01703f2181c143829d23722eba14ec29d23720a143238603050e07e400b927506962df214ec2850c8e07e400b866f02661c3443287fd07821f8c145d5d328c10a1625d801703f2181c3088603050e1adc36b828525d22ecc5e391f510ca1fb43cd927507aa4aa45cb428583f21f7436b84bb050e0a140149249163d0a160fc80170cde181c3018287091612dc386886710ca1e243f184d10772173433d86bb0d721264a3489ff0d4e0974059828b05720a741428a348fbb005c0fc8607050e2bbc36b84bb050e2b6435b86030bf60f5400b866f050e07e4099870d10ca1fb4954927515991b5e396828703f2005c3089249125112ee0fc80170c0e184414386d717b21cb435e9347002e19bc0fc8607050e1b5c5e1870d10d21cf443287fd0fc6122c59a861117b219ec4d589ad0846186430b82f50ab2162c24080e50fba14ec22c83b928c2134426c81530976460259ac1f9002e0a1c30386d70cde1af459a8bc309161c34434873d2556163236bc6b70c0617ec0fc80170c220a1c35e86d7240a24a659d802915e51b5e36b936312512cde5898029159924a6214867b09324672431c55110c50c5e18b88528c8f0a1c0fc92490c8e2c14484c029157d191e0fc85e10c8e156435b88f68c8f07e428a801723ea21943f192a710d21cf442f90d524920bd435b84e50b1a162c0e881cf0c8e2aa430b86110c32450c494926f12112aa628a91f510ca1f8c95388690e7a1ff443391650cde419c2e794a90e0a1aac37083bf047a134c5d2800925b9191e0fc92490c8e00a45ab8ab08c8f2d5c57b42bd8e522c02143c1f9050e0af435e8565248a04ca257c86710ca1ce43fe95fb065646c21a5c5110a3d0af6143856b24920a1c2ac81f9002e19bc15e86470aca15b41c48133160e0d2c8768aa8857b005c33782870ab207e436d82e3057a15942b6838702662b04257834b0d162b4a15ec1f9002e0dec4ed922b1566224c15e8ad48a3f0f048c291cd232d12b68ae918486971b5c35e86b72a824cac1f492750a3e1484300834b049a007c1898639095a2cbe067847c85070a2406f82829617186411e94a895430c9c42349f187724a6a4bed0d523b1122e28a8132850f005c143848b22490a1e0fc86db002e19bc143925892bb49245874287802e0a1c43291f48c8f492455142878ffa07e436d8647050e04cc35b895d09ca0e243d19249154125769248aa8905f0f9423b47a38ae62dda323c1f905c60a1c09980170c8e18444174647870e191c0fc82e3050e04cc36d801705ea257443a9165105e199c978949525d6174411d80e70f46552a4aec1f9050e04ccaae882f8e5a06023d1c15303a643741a7464783f20a1c099872d002e07e43d1851b0c8e20bc0fc47a3802e07e41c382e30f464bc40c0493f8ae614023d1c1f905ea005c1c387a3105f0b8c0c047a385c61b6caae86670d12525497588750482421c073895d0f461e3c15f47658a32146c3b242bd878219c433e86bb0d72523c163826108321d4c14b81f501664c4c94542bb857a0aec3a147658482039c9b64287850e07e436d80170d7e19bc92c8381233d191e36d955d25224c9a143c017050e122c8134623a4ea243a143c017050e122e4388317a23e47d2143c1f90db6) (ReplayFast.packedGroup 6 0x7860bf834103c22ec20e5c17f06822ec40e581e182da05cc88a8b38839704d40bf8341176212f440483890ad6234c0e581e10eda191443c48d382fe0d045d884bd10120e242b580cb11a614e44c1c80710ee14da4aec41f092e11e2469c13502fe0d045d884bd10121b9c2b584190c8a106c8378b6f10e6125c3f6915e901305fc3958bdc85d343e47604207840e0ba22a4c9b1135e19bc33a85488d7312742da4619a1521c421a0c5510ae20d022a4d53d17a10d062a4816d0e5626c44d7817d294e2ce41a0905317290d065ee83870ada1b9438d887310e21e7c824911f208642641bc8a371532528410f8af107060d0230bc1a51c3915e61c48af08a6f43fc578445582da1c942ac817d176214cc25e941f172910f687490d710650d8e20283ea82ff10f45d08709130625fc1b1855302fe199433786771776234c512417f86c614dc593922b144a097c1bd817f15c10d8e5708363087a2e8422a89371709115629b8b2708aa2a1c29ec383217911565ae86750a6e2c9c404816d15c20b841c1912f101225fc4c1843d174205dc0bd90d3002e0d8c29e84bf0af21bcc50384550c2d14f61b18537164e0dec512880915c20b8421e8ba1130625fc5c290f90dda04d429e8649031a1ae425a890d177514f621e8ba10a7a1862404c43d17420d8c2bd843d174220243629328901325fc4c1843d1742437c5ae801710121f9c2a684b3098a25745dd866d078255b24aecb5d230a217c8348537164e53ac512896715c1153638495550a99186621e8ba1098a131c91594eb0c3250047624959896e211a4a4c0e129ed24fe0608460887b10f429b8b27144a268c570485b8f4e0d9221ed22b16ba202440385372ae62c9a21bc43d0c7e10da31ac5c30b8218d240fc6752a6d1ae6109920d2476044c19f840f06ae026416780c3052118664c1897f077248345dd83c116ba1a0c06384612b32436a1b1c3630cee289433a8b5d10b655f45e243638a6e2c9c30c837906f62a1c5128d531776216c5e286190a6e2c9c1bd8a2510121f54abe8b5d07820a741b1866da30a4574945461997921ae429b8b270c32207c512866d15c1207e5e4868b1782170c42d8bc50a6e2c9c33e8261206e2d0c5d0461990b62f145e48537164e145c40f885f205a186438c481f8a6e2c9c12f8a2525de207a42dcbc915c21a2429b8b27070a1b9c38c88712092447ca298a871292289449f898312fe4d5442d494986f651ea404c537164e20241bd8a2506f22a1c434898312fe56f45ae9355127f47d45dd485ba30a2d72404c85b144a20245e288690a6e2c9c88d94531776354c543485b90d2468241ec6690e1d208e373931c903f2a1c41e911b17752056338870e90131ca45e488770a6e2c9c4048a250cfa098457086e7070a43a45e085c3206e428c5d0480990d214dcaf78b268fa709843e945378a6e4452400c25906b11f7612982168a6f14dc0be8ba08f47108459547499c263c9c0d58eaa876319e41378a21233e0ec435f94b28a6f2d3c5ae85370f462f241c7898312fe05d40bc826f006e436c3a480b32b0a1f7433f8a1307921adc35e845d076e11ac3924749871e1d2429b8a2510020df4ac28a8690033f5c0c78dc68f4715ac3d147dd977609bc3a48537144a2a1c10d837d03fa3da23d1c7490f4621c4870816d20511e8e87f8ae08f3740b486a84bd0ace40bc40f47498e92492454347498e922b841c0941f170a14dc512837d05b61bb409a836d246a31642bd90471742219425e88468e932f2435cc38915c114de1c68ae10e921ae45dd868104ca1c2c4c1897f23f209bc1799479179240ec0be8ba10ad614dc54382db178212dc92547498d722eec3408265130625fc1c791f905e61cd441187d28e6b0e3c137868104ca1c2ca3c46b98e6a2e840be873517422b8435c8bc907121b9c9158b5d0ce209944c1897f102a0dca39ac38d0d722f242b58ae104ca0dc40b69029100e4a1235cd22b16ba09941c791f906e21b1c0b6817d1742578c90745378e6a2d748eb8bbb2a662e8435c873516ba1a0c5e2907302da099438591f510ce217c3a4916521aa14dc322908d178218149118daa8e6b0bac39a95d717411d2642f902d0d722f148f9838105d61aac861956f17911cd65a790728e0b029c01b46b9930619f44bf907305d6005c132870b02f205d4a3290d324b6081c4fb90608c8f19bc87646198dce2b8230bc7092a3110762458bc90a1e2e62194c017008e011418f42e98416426c0fcc601083a17f200dc0290301005e0fc801b002e0bd417481330ac60ca225dce0503863a021e3c75f0e6a01840934329896a1b7c288866f23ea2434433886510d245943f187ed0ffa1cf428d92a716b6139c42694c70c320ca45d24367883e0f1a00dc01b0e5612ec00d81f906ce185c01487291591185e1b384bb00361ca44ae436780361adc1b383e38af223da1b3c4bb0c2e005c0fc813323ea219400d82f50d6e191c1b383e28c8f006c0fc86470e522b52323c0290e522c6a30bd585003512ee00d872b03f2005c30884ba8be708ec15f878d0ef61d142f8c00b03fd173e0ee92c71085146e1df86170b9d0f8e28a84b70fc613441df84d3215a47d49a2919b10be053440790d522d640a40728103024e1d843e5848f0c222aa21dec17324be1acc29943178d0655c20f0c1e10a71)) (q (ReplayFast.packedGroup 6 0xa8483b8093183633dc66693e3019a316c0db8c8326ee2fd413e809d263d08667b68d0b068e0bd42e085c70662316c2a5813b0126056410c93c08a970bd47b68d0b0b82170c2e385c5021a04549e08c83271608646a480970bda34bc1f59051176a05cc59e43cd80ae016481743359eda17045038335004a01fc8b888dd025a4f8a19aca0720861bac32d86d10b8219442e185c70b8a41cc9e493dd23be0b1414981f520ee086415880970126029401b833514ba152c9ba83cc8a973db432c86cf0ade065c232854b1896415e0b98a7e8adf1b3c368811f027e41441e6d05714fd0cd605986510cb64f2436786d10b82171406383cd066a0de45988b050cde423408f813f20a215ba846c5c1166202cc32c86cf032e152c2b7c56f163d0cd62e085c70b8a05b40c7907126ea0de45988b05066a2c7a839c6d123be2f025c2cf6d1aba0e745c24a079eda1b4435d831b20e61aec7b686d10636281c54c85c30d763db4368831b20ee0ca432d92f721a603441584c5398a631cc2f68c60940f3db432d8651058a281c14b4c4b98f6312c1988c7e971f2e3c3534a078da20ca435d8a06a0e7170c83b865b0b82171c0408055042e0b14158506fa7023272830c465205d410e2e186d123be243c0148bdaa06307f4664502f98b60cc467150238cb61b441ce90409fb707d45b34f6d8cb60e641d18c31055d385606e91549aa335446b54d359a6a32ba6c5cd8b08020ffc6ba4d8ba54636426c1c5c10b8a4e0a6a8cd830bda33a269acc9d0bda330a668c66f28b247d265cc3fb0802358a618c5c30b8e4d725eec27f0502331a5ecc5cd19a92f5e5a78cc295c32b8467f4a2597a6289454d4b598cb61b445ac4bd1949a0de4557416f947605bc4fa4bc9957e2dcc0148b0490d726844359306953317042e38a98978b327c13d8ca497832f048ac4bc38cb619448584bc186fa0dec52e4bbb97ea34ac2198d3288bf17042e2938907a2155422f4bb197d2327c13e8c9a974b312c60681ab18e92e8620a8634970b194432d8293170a341a5cac23d0482331a5c2c6bb0da20c6c6918cdb1a920bfc13d89d29707090407182c296ef337c2f68d1296df170c2e284f707d52d7666285cd19c92d6e1be916896b3518c1b94b4fa732326a59cd3bd19492cde36883290cb6170432885c70d760c6c97b87dd21a602fc14b4af18b82170c5784b358da21aec18e4b27807e2c9611e9154927f1964328893e9553171c2e28aa896170c0c66a4af19522181454b430785ba0de41834ae19862133c67c4ac9832a1162554d37522452a661278216950f330c9ed8c9e946f0a5c10b4a2583fa28e2505ccd70b9a359222fc6590b8219442e2840b08be0f42503d2f7017e434a4fdccd11ae617346af49f7822a4faa4f8c30106063db24dbc4130c6926ce54e8a910c0e2a5a4d8c411228126be89290d7141526b6099817e92fb1b6c2ae848b12fa4d0a4c1c48b0e05257e33a860b265e4612469c42908fd223e20f847e90f3190c92a486180b6015420f9120908301fc041852c901301fc04185288edb101c20884768af3011ca0a42e98af2571c174473580ae016c285454985b60d1c98d42e98a9215e417487350ada15945c1473591da15e2174c559136e26cc17446198d8e52fa2bcc549167615e42b28b248af315442a48b3b20a615b45874549872215242ac872508521b1490345498a92507c58745498ac61cac59245378d8a1c9222ac05b28810f2609d895e85d7107c22589fa839703ac41283a88237072c59c811b176226c44d782eb05ca473a175c1cb1672046c5d889b1135e0ba60be905483970f2442f902d05d22f7417582e917ba15940e543c9936226bc8fa8711230a57bc5e8837916de28dc9aa8a9885d30ba42ac83c911fa2e521e4c56303950ba6174816d02362ec40e585810af641445ca85230a1e362c8a28af085d3046c5d882e90af6046c5d881cb0b0241445ca85230a1e158c77f42e982362ec40e5857b15e20e4499b8b950706158c09a82e886df057494143419fb639542678fea85d72184578411b8396157c1758a99068228dc3b6836f06f22ce4132838f20820dc4368816d0a9214d44038869135e0e3c13283712082046c0bc89b104de00dc36986bf0e1a47d48c2866517a22dbc39a83c9018e51dc1db845d080a4d5a1b7c36f167209941c7904106e21b440b685490c3214d21b7c2dd02e61c4c92f8641245646a45b7434185d62a641be8341208e217c83490d506fa0dbc59c825f07790dbe1c8904710be435488a836d0e4211521a0cbdd0af214da175c341146e19dc4048b3905d61db41c7836f02da267a3b6cbdd0af21db2404c341146e21041c18af08a6f2f7493985368edb354429b4341868205b483981731671152620c841b218a2dba1a0c549133d072e0e58af083c30de45a141cb90120e240bf8341176215ac0e58b9503c21db459c923d05c221e45eb868b20de21c425b888e90f305fc1a08bb105ce55cc5b7476d90120e240bf8341176215ac4c181cb172a05fc1a08bb1101215ac3b68bd705ce44445b7476d82fe0d045d888090ad61a2c83788750e721db450583d503c205fc0e58b950ae620241c48341176215ac1c68efb23be1b1c369961921411db60bf8341176220242b5826b03962e542b98389043e0e3492482af15323f64162837d146d) (q (ReplayFast.packedGroup 6 0x1e46888077002204161808d2a80ef17042e18231048a09046b48cf90d46104c319401180f234440a781051592352c0e9834f0ea21e34083839d00f2048436886bb063e333c688814f19f21e3c0088bf9031e3592008c03d04fa02dc3ac887f002201dc3a0478f8cb61944149410780f204842e085c718b633e4083807906a7048459a434f80f234440a787a10ebe0d4c09385150202358c9fb8c5e820b01e468885b70ee61e3c1608ccf069e0bd4082434f80f234440908c5b19f209042e085c7020f086c13982be820b01e468881210b6e0b046678c5b19f209043b887a10ede1d740a7803d024e0d4c1a780090202041c08286e10e8a317c42285191972214c37f42c18ee21e843b787790eba053c01e823d0606049c1a9834f0012005408381050dc21d140ff82030e9619cc40c851a80f30b0403c8cad0732352c564c1b50362165e6b3846f183901e63b48078876b0a046954079959232b403c914b190e0ed45fc8597074233e22cbc0df0b2e4f12564cc87029a408a1dacc87076a2b2467c8c1b204734ac08180790eba049c17a830526f2333a60dc165058203d402180790ef205440a28d6318be1044844914719ca09446678d2b04f64f42564c2c10086040c03c875d04aa2b240938151028a358c62f8411228d2b262e385c1051a333c1828d2a876b32b464383b5034a30721daccad190e0b0423781a91acd0b0603c8779007a30c467280510d920ed467c8235159232b40a68d6120860b048d34ac9876a33e403c877918623394364914b15922fe40ca8d649593165c9e28c870ed306246b245978b82171c139827d256e333a1dac0790ef230c467286c92296165c60e83b517f2027405b827315321da466743b58b8e17041468ccf1862339403c87790eba34ac18293d104e62b240538c870206049c0a683b49593196432894e108b2063c0ca8c87195a040c60d459780f21de46188ce50d921d7402a9023199e165c656814d1592010c05290d301fe34ac817c305024d2b266188ce500f21de436490231592333a811c05504aa01e48a585c10b8e011c9bc8217051a0bd41398bf90eb24f140a28c8713ee317a2cbc0790ef230c46728ccf0b2e2b265fc87699a560a049e845979592165c69546c99ac217042e380e701b603840728cf9183a2fe4656828d159234ac667859784e64f42160c3ed206101e6618803d19ca01441608c5f028a40bc830874100f21b246b0407999ca0b0462f8145205e00f402890610e821da403c8bf901be03742cb47698f92104420284131ac6357c6b484e10bda0f72364c0e701ca165e67c83b5874232b203cc04319ca0b0462f8145205e00f4028876920c21d0409086c30d9e1b4436485c30d76165c6b19395076a357c03c83371a960e5467c80e301b232b460e8055014a061c9dd459799ca0b0462f8145205e00f4028876920c21d040b4905709b6408c6b385970a49415e0808145026e0cdc6a5839520ae33e2830cc5f07da40c48308d6907ea357c235846d1ace071460e506184b226da818c5c10b8640c282bc0e3072e32b2818c31527710b06672878b074633e411a90311ac2039c16090438b82170c34686930c5e35a2818cce5074633e411a8051007a170c83c8d691972410c3a080e32061410e0a69031874a32b2817c235047233e46938d68a047136c2e185c509be138c6b1912d1abd3f6e02882390e81349e2e085c30d4132e61f68cb907ea338e5b78d5e98b71b4435d831d25712b2632c86511592149a60dc14d024d2cde06b80e31829281e30386050235182636886e7071218248ef85c10b86243c52b868b0e3221c488f911a8c1330c42e0909b1a4e0ab49f1846518b6306c0db81ab1906061465243cd879a068c0d28c0a819b033450383810cb619446718609058a0a4a304c0cd140e3f6c304838314ba2cdc1a38b3c9fb703341c0865b0da24102697c05500b20ada671c65b0b8641dc95c82ae940f03341c08f6d0cb61b442e186bb140e0abc83b831a940f03341c08f6d058a281a5c2c697219620f25adc33718ad2cde4fa85c116623db42e3821b20622972503c65b0da21aec546831b15320aba304c6091eda1b4435d82c513ce2a64811831b17a217045758f6d0da21aec18d8a068c13170c30480cd07022bc632d82ae8c1341dc30449058b82170c396862e91bb4fbc65440cd8b8203342e18af511ba1a8448286098b822bac7b6865b0da2194435d8608940f45a45264905920a3db459b938a91bb170c0668aef0b822bac3038fdb17091826149831b13ce2d6c526456f8b86171c124822e8a9741bc65043cd989a06dc6074335808a171c2e280a9021e00da150c1730abe486a10cc5c30b8e093411740cda0860cd46938f6d1a160f340668219214e2d6210ccf6d0432342c1e688d916b108663688d0b0b861aec18d831d20ee4182066cf6d0da21aec10c8c5b019a119418e40cd819a086462d8a5d073a33dc15080e3194a056c94c813b022a320c828905685433db468580cd0432316c1ce8cf704821704548866f14ba0a843c695cf057d0a867b68d0b073a33dc1208465186e053c3d0802906a508660668f6d1a161b442e085c30b8e1aec02783310292338c11782ad054241dc118824d183633dc18d8d4901b2235c5488af10c12469a066cf6d1a160f342e185c7068a0864671822f055a) (ReplayFast.packedGroup 6 0x74c2fb82be8b6f004435185b69897038c06e8bee977b05540a38c6896ef014c0288ce68b6f3db42db48bd917a35ba3c7c78f0021210e61891668b6f16dc4214b5b82aa2a4e0a98d18951f03949f048438b82196488980108b6f16dc008878f0da21aec2e385c12712025c32c91dd042e0c7c9f18843052a3662421c651248516de00880552712025c3c680491552032c9c781cd0cb2170432885c5020a0f448ee8a8f16b242945c8895510860a9435385b70b6a0cd22dbc105214a25543618651054a1a9c14a83810d9e141c2db85590e460334549811b1c6613a425a86e522c621c46c28ad6952742949ce89549087210c4aacc99034631ca421c65b055e170c421895518962a4c4878a9506f234fa549c1a318a525562e085c315da2ba41668a0690871b0c36785070b86210c5ad8a9312aa2b1c37e8b7696b7170c0148b5b121e1bf49504b918b86171c1174b8b9b224fcc6b94b5b99be2d6c6864a939086255437e8d1309c2315a4aac1a318d1032e008895501952a3e36885c10b8e1aec18d8217012e4e224aac65b0b86171c9c48097074e0e7c11782ae9087323c64c86fd18fd1dee7198b910c16181c5c542958b862a3c62f8a070c222a4a065c0cb002217042e28c0f285e1a8c6618c61193608fc01f80550092170c2e38cb107fe0a54a3f8cb512aa327c64380e7177a1dec8e48c4d021a434c0528bb126ba327442182f521492ef60828c750ea232ec2e085c527660f445f48431013e4ff24aaccb10b8217144aa80e119722fa24aacc6119360a8c64e81dd052a51fc65a8105198632c41ff823f007e015402485c70b8a2ef45f480a5006e0434626814b12aa0cdc1988ca9073232825decc9d00a231d46618cb107fe326c11f803f0b82171404f8bbd0e82452c667d43b07a12ef6a3f8cb502ae0e8c6504295998632c41ff8c2b199e2fa4070829519c6053c0a88ca1177a32d2671cc6119360a8c64e81dd00a2330c11f803f009217042e287412296338c63a8c3b2841338e1518c9d00aa27dc6268955195b0cdc1528ca8852b32c46678be901c230ac66183ff18c2326c11f803f00aa012432d8651150e1a9c5d88295113e32b44fb8c4d028a17042e28c3b109532b644f8be9185631d49e287510e8a05446564ccf8b8a170465cc3d108a632ea656d47f1969321e6508cc30dfa321a630ccc318c2328412286a319620ffc2e085c70b8a51fc65a81570dfa321c1468a9917d209cc1e8936301c210c465780531095321e3288a870d4e046a630ccc30d4632c42e085c70b8a09449bc93ad042e0bd4615947f196a054463093b3007a09cc1ff865b0ca22fa414b80e10eb23f6c1518c9c98c319648ee878e98bf170c9cf8a8e987710c41e84c1d86624b72065c0110d46004406586590f1a11e260dc5c10b8a0f446bd843108a6510c5fe439b837a0e6c5fb4bf98cb211e2168c5c10b860b42564c3f31d591a8e205938885a31a8c16849cb8b821714a1748bd9b0e138463647a1896a135a3c7c5c10b8a0f423c6c5c126c51da66b8876909ba137c63047699ada138c63446c980ae045436447058cb211ea1a9c40716dd00460088c3b08ca0d4a319c6c30d9e015c02d8506866b0cd40bf435398be35940088c3b03260d4c656459780aa49321f6c6a524c10ed620893c286c710442954353802230ec0d181ab190e041460e43358b82170c9cd42c1821a434a083c69f0c5d041602a833480f3170c2e2836280ef122c28e4011802201e46888121048208f467c8c5b199d00460088d6100f234440a7807718be040408381270ec204143be8352820b04040278d6100f234440a7803d0b8617143ad87610ece0c8c1f693b907e2357c1f584db026e0cc410c8ce480ef00446b080791a22053c01e805700ee0b043b08597020a307402687410ef218cc667830327fe049c64380ff002a07fc36483b517f11b262e385c500861c12319c0111ac2165c03b8079020a307409086d10d760c7403c812118b633e40268d11029e00f42e085c72716086c6b4827327510416160876100ae01e4688814f0c66333c02389f7190e040c08281268c670b043b0863319f200446b0859700ee015c03c8d11029e00f418193ff024e321c004801513ee1d04021877917f209f40ff463380ae01e4688814f0242316c667830327fe049c64380ff13ee021c09d459781ce039467c83a719590b060088d610efa0b041a9c0e701b61b2467c8c1d05463392160c0111ac201dc03c8d11029e00f4328832300a601440268d5f19ca307416084070812358c6b482a30dfa33e4353869302350b0601e80111ac201dc03c8d11029e0c8c0268c1d00a6357c5b784751ac6359c2c1805119ca01e4688814f0b6e17041a98319199e0c0c16088bd03a6076c656435382421b442e186bb20ee0c7a03bc3ed07fa0fc46718d62802301e41a98011190e01dc65681a9034a165a03bc3a719f218cc6678011190e040c03c8d11029e041c09387630f4a1d843be80770f1a1da413d8d2a8ed317042e189cb139a210c3b48ce5043235a23c6c6330f1d1da603c8d11029e511a319c011190e040c03c8d11029e041c09387630f4a04842e08c5b063233e4672908706560e7c6a5434f813e037c05b410780f20414688401180221da465640118022037406b8bf9183a010c02a846f13ee359c0d78c5e8023)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf5c0e387b717ee1dac156813717da0cc41cb8bf0872b06ec5f341dd820e2f940ee8be1072a2ff40738bef05462fb45f1810101ae2fa403883a118b62fc49f18c1c872b300c0ee846f17c1077660080d717d203645f7818903b9041e0838bfd01ce2fbc06b83a717d1041e06b8be9020e2f8406c8bef030a07761cd8be6820f2f940828be70376117a06bc0dd01ae07749db8be1020e0e545f2445f88de300a1cac46f035e300a083c0dd03ba041c9db82d1180e035c5f082a317da11b45fd85ed072a01544fb845e872b00042e085c3008e0e544c6445f83ba037406b8be1276e2f9c23781a918050e562e68bea844b2f9c0d38bf683bb041c07280d3044a2a3c02a80a5054634cc67481dd072a322c15281a71a990e562e385c1051a334c00083b90cb219449bb8c3d27a209cc4c080c883bb039411285c7020e17041468cd3151e0a8c67481dd00aa010c05290d301fe01bc03887770efa1d8424a8c6325aa117c1988d4d072a345224acd3300860b048178c3c88bf01c419b92d4844f077403980710f0a1dfc3da822727ea0d1c310422581ae089422f81070b8e17041468c110086196423f84952816035c1128c230002133c60481971849125606b8c1f0002041c1688c290b9a1b0c36785c118161254208849d1846141c27081d116fd125606b8c0b0002041c1688c290b9a17042e1849518464e542708b890bda15bc609449581ae302c00085cd020e01c406985c10b8615bc60994070bda1f344c88785227e461c60b445f820e035c11286c30d9e01e4202846b184a117c28285a10d4a425a22fc0d7044a10146128b6f18460004267819718110896112818f08de1b2463681af1b29089608382d108de117c11281a9193108962e381070b820a34237846d08be06a4151800118f631e4644940703ba1f343c2822488bf041c22f8c9485a3104c168445f834e0a946ac410781c6312c59b80e519f6041c0d7846f1a05041e62a86c908de31f40d48d02819708c4121823f0929004e2e085c3020d004607181d2801f0fc41914001802251fc00889cb001e00040098d91047230c46754013802216dc2e085c52766004a03ac5c10b8e4e9c14691668027000422f82390026003c00885b71b06032c3ab8ce90b1201d23abcc31001d125632d85c10ca2171c51b8cc680eb01d403882310b82171c6188c2f17da459c9bc821705ea09cc24a445f8026000403a80710462003c00885b71b06032c2e085c7275631244219379042e0bd4139845f180e12563ac94188027000400793ad1085000600780110b6e360c6c580cb0b8217140008d751b220394009875727660f445ff818d0862323ca1087550f7a125434983a319fd1d5e0008c871ada004c06580110b6e360c6ba80e51b224f3c620803d0eae2d6a009c0110b824d8c007834308be1e340008bff019600442db8d831aea03946c586a30f1e10c49c48013191e068ca108c690ea21d1423293ce802700442db8d831b16000422f8bff001e0d0c3c686a30f1e10c40658d7501ca17042e38097031a4f3c3a0914b017a09cc10b8cd505024ef2000c00f002216dc6c180cb0002162400980e3074633ea009c0cb0002003c00885b71b06362c64386a302aa17042e28b0b007a1d0403d914b0f6e0f4400885b71b06321c06585891ad610c42298bfd0172004c28783d69617032c0008589001e00442db8d831b16321c3518155068617042e293b307a22c2c3c68bfd08622e46a248740800300442e085c5187616dc0088d831b16003c643800096b71dc40e980ca80031a8c0658155068600446c180490b8217149c483d10106114c9db878d0e8201ec8a587bd091a35ac5fe9421191602e4a218001184213844fb8c628f1b00f401f803b18ae2f8a351cc3116ed117e00885b70b8217149d9400f802216dc2e085c508be003c35193b3180d1a8e00885b708be003c0658d830b8217141e8845317fe2ff45f886fd0b1215540bf445f8cb6170432885c30b8e08c422f8245047e08e46648cdf2796085a22fc2310b86171c6918237045e33c2007c6a301962d6c00885b71b06362c00780cb01ba00ec00885c126c650fc6b9400f802216dc6c1800f0d46032c06e803b16b6362c3c6943f1a25003e35180cb01ba00ec5ad80110b6e17042e2800f08be31041e89363086235b43ab875118bd2c2e61e818d1915117e37e817f002217042e2855507a1003e35180cb01662d6c00885b71b06362c3c6800f0dfa117c0bf400f801e35b2351c0cb16b600442db8d831b1617049d586a327462e4468c800f26c635b2007c2450196037401d801100a61d5c3a8803b0e821d742e085c70b8a4e241e88097086202e4425800f04e6049c10b8b0a9723032c00885b71b064eac06e803b0d862d6c02486cf0b86162468a86fd048a31fc6438d6b0eae1d442878c1b27123084041809713ee2e442838d511725321e3c6801098ff032c00885b71b0603749f48c7f0f1a35aa63fc09f007617042e287570ea2333a351c0cb01ba00ec5ad80110b6e360c2e085c507a24d8c218818d27d2027c05c87510d461d5c6b685891ad51a8e351824527c931ce121823b0482336c9d68d2298c309648124c5f8172510c04f8c23020a323a62bcbeb275a2fc2351c245047e34549d68cd28583015c16045b7802217042e2942f0b6d17de1198cdc857f) (ReplayFast.packedGroup 6 0x21943fe80650b521b6c30186ff0a22021443287fd0b52019436d86030dfe1434380885f205a219c405801f00be19dc04380210a920d1c46f88f311ce09ac1c686270dea23e4344955d260a1564a19886c8a9302142d480650116217c816801f1152231c313850b919a0e249b9408b810a21943fe88671016017c33b80650b521b6c02380490112022c17a80172492152496685e70cf2180c31b87010dfe0d0c28683290d8e1b4c2db85110a16242a2dbc15700720b8c43d88f90a321a2415d86968a9323bc0148910810b40ac02f401f80be19dc85b805f0cee1c3403285a921d20e040428089010e022c2f5907500be1b6c432801f0c1615244c988ef059a00a4157826b122115262dd80470092180c30585e50bce19e400b88f9119a0df42a4401f90ca1ff4433873900ca16a487491250ab2021c36d801f0e021bfc41888330a1a0f5426e832b11ce04ec281405f8b6e017c03285a90db644540be959b111516de2d4806500be221c17188828b631a2433493408b5316a402f88a08b5301942d488ff0dce2d3448e85b1224e25b22d8c8ff165a01922d4c37d06f62344924891c8b2f133c803456f809e46522a5c1fd16cd142e043801f07d2471a24ac27f1eb1117e28986df0e050f5e39d864d07790f1e78283051e390e8677092971cf507c67a0951d1c6d01960f8806503e2021c00f808b07422474394811b11fe0b84395852d12fe3e3c09e894f0fb212d4376850f10ca211c09a8c6687431ca40f883a1123200a447c43a18bc207c41d088650fb10e8628a87fd078e0f5c301861108be1c0c3fe83c707223e3c24a88f30742239a24ac047009200a41a389112a4e22ba22fc6030dc21b7c479927511cd0f5e83381710db21b848ab88e6878f1b743059066874351f437895d883e307c4043808b24920db42ac911502fa05b48ef87290d7e1cac29683a10aae48ac044808706b20f1c4cf88b912da222c1cd848b06fa3ee21e3c047009219942f48a668743021c045872b0a5a477c368911502da05f41b68559249209ac385804500860684a2e84730cc61994044808706b201140248fc5133e0e6e47488b9068e25b20f8c9bb010e0114023808901162404924835911b20d1c0f889570a5214447b18e4b060a3ee20f8c9011376492446c83470112021c1ac804500860124045839b1f8a07c40d0439ba22a05f44b7816d1376492448088d9068e0e8416d86e107364bf4429859313050e86043801f02750e6e043808b23be1b1c36985050b4614b2032c901137600a4490406396662132030c3c12089017e16294f080bb016402a8661056d002e0268df100a23a5c1568ec105463a7c02e805f00c2019400590771d1a018c1398eb7052217cc1828e2b031606441cd406380a23a5c00590771d1a01346f882a31d3e018c13d8eb6873739bc0d38e8480c7018c005804d1be2014474b82ad1d9e226c44f839b114a1c9437988a3213a182c76e439b80a2014c4d7406380a23a5c00590771d1a01346f882a31d3e0e6c32a800700be018c6388c6f0d1a523c33d85271b4a09f4990400b80a23a5c0268df105463a7c1cd86551d9e31c463785f91dba002ca47867b0cf2426c2938e8d1b4a09f444a85cd1d8e0036201896880173b3c0288e970bf23b740268df1055a51f476082a31d3e002c349846d1da5002e47d83891369002602e800d00160024003805f060a0f1c960439b809a37c40288e971d9e31c463782a908e10e5696193fe83bb1a4c1ff91a6820f0d1c91441058ce24c4200ac0d7002a0414626819518d9041600a80d7020a06440cb8cba820b005406b8105030e063c65d4105802a035c36786d1023e01e408286cf0da2047c00a8195020e06dc6494107832a01e4612406f9b0e01bc6214105879a31d206accb500de30aa03cc0430b8e17142cb406f899e000200ac0d700020ee408380df020a005464f8d0103262b8200ac10701aa035c1ca80150ade0e846268c0f195a327200ac395020e035406b801505460e846074015872a07741688105272a01e406b806f00e601c4000839b074232d464e8d35195e0eac27083db258a1f3400a93f887370e5406b83a118990e560ee82d1020a4e5403c80d70ade0e541d38ca10b8632d46618d350dfa2bb21cac56f074e152a0eec1dd020d0416083810503bb038406b8cb101be0e9c67d41058736041c06f80d5182a11b40ee8167082204141ca439b874e07721cbc001077217345ae937d066231421cac6c30d9e11bc285852483bb041c06f80d501ae303c64f846f08da035c16882a31a6a330c6578055189a1044069800107721b0c36785c10b8632fc28584e3171225145a7913f049e316c0b189b0820b041c06b810503ba16bc2d08cba83bb038406b85b11961041636186cf020a15cc2824105820e035c08281dd072e0e6c1ca8c4d0b5231b21cdccb50b52361a1cbc0010772196432885a708c10e5606f80d501ae00042e085c30b66303c64f8caf05a20a8c2708d35168a0f045c441dd820a041c07080d70cb232c46bd859508ed041608380d501c2000403c8c63184235d423a8d7f0376322c08284cf1879041e0838bfb03ba300c5f280d717d20e545f3818918010e560db847517c107765f280d717d230040c48394820f2f940838be3020207741cb81c517c10e5e27180010756035c5f4806f00e6)) (q (ReplayFast.packedGroup 6 0x19bc4788819205a205c396872b140e26e4418912507aa15648c944ed808200f424584d8896712dca9542c18076010425982c1125e19d4276887d12c113b621482c1125e19d4259803b007e010401e870f10ce21948b290cf0f121f8c3cc85d3086e10ec26b87a11316120432686b312860a2418585771132231423b942724190b0616089a5093213b44b087a70cee424444c47a785822694020800109da2584506825d096600ec01f803d0e1e219c432885f0f121f8c834828909ae1e8444c86b312864c8c8289515121d13b625984b72a561f8ca9c44b3858226943d38961096622644b984ed125d25ce25b952b0fca433c01d80410cea4a22276c2d30932031c85c84ed24a227fa478c03f0082174a3d3c7a7096622623d3c2c1134a01040009323121e23c401489a889670dec1be890f24922312160c2c1125e461443287e310ce433c160892f0e3e258401d8041007a135c21b84b3090a49144b942c18082000434687a7121e0b044b087090cd2264c9728898932700ec01f837b13251e9e3d388670fb11e9e8b2841f0cd20104000803f0ba6262c33f8a208e3f19a401d804113410b064d2866905821e9c38f42c18cd200ec02082c1125e268620d843b219e219c8c2471f934a19a401d803f0e3e22644c9c25f05121e2443391a08e3f2694334803b00821c7c497887d88361c3c868843a8e3f010400092e50e0e1c7c4d542c190fa00fc020837906f6231444c891119a2262a00fc01f0581264600f89b0931b007c5ac4981803e2aa222ac01f08a925fe00f92be92fb007c92d497b803e288a4b7c01f13d925b600f9054904f007c41344fb803e13ea136c01f04d925a600f94a692af007ca90494f803e53324a2c01f293d151e00f85469243007ca44491d803e526a48cc01f228d244600f93549217007ca354907803e44fa480c01f239d23fe00f9374815f007c05748fb803e4bca47cc01f22fd23d600f918e91e7007c7f040b1803e02c2167c01f059d23be00f9148919f007c4674849803e212216bc01f05ad23a600f90ea91cf007c86d48e3803e434a318c01f0c61237e00f908891b3007c83d4037803e00da04cc01f0131173e13d85ce91a710cc6d148d184fe09ec6ce48cd84fe09ec6da48c7a9064c2442844af8cde47d425790ec917f1c1cae8482d803e1044416420f812e112ca04820f07a522e62c0897c839703b40e5400f80a6003a45bc05315911866369861884ef190413b45cf8466173a459c671177122be33891ba915315848f348a582064f52450c3ef2861002614080088f4717143d144c1898247da44ac57b11a51f4e1c887d291170e4428b4887802e2aea441c01725ed0c8600b8320863b005c18e400b809e002a3c3c3f50f0d21ee00b94ae90db4e2496b4843896a31aa419c6db29251ea69e980008f1f007c20a82572291003e072800e8b5310cc2d4478da23e412416e92ef0c820d7a3bbd125204e23d23b5c1a51bdd1d6602a805b08f20174330839d22f51d5e32a84788e771adc35e85068e0336bc7a184331e811b261bc87a88c1305540a987028bf306c40d68df08be7444498a885c8bd31f6485d8f94863f005c18f45e589e648621a7c27f069d178600f90348b6f00ec5c843ed88220fb22d4c0dd284115263fe879f0dc20d1ca41833d0c0643ba28dc67d052207d45c74517858a498a285c01f0d9a4172284c2db068e497218dc017063513360a581491f950bbe00b82ef0641132e24589ad0a1e2c421cdc15b20e10d3613582ae8697007c02b90808653468ca6142bb8cc211720fbc3470235022e88f87d881130dec28b4087906e019685d87d880bf1a241c4940280930f04010404790be0116834902d0aca07da021c6e70a1100e634486968043411c8ae9044803f007c02f867700ca16a436d8039004221ec02188df06f657bc433886522ca1e243fe851b008a011c471959511f21a2430893270e0236ac0ab82ba808f45941a5829d234a239c301927511e5011628d87fd04be1b6c16e81fd22f20d3489e82832109010e010801f00be16a40218049249222a482381fd10ce19b48b288e3134218444ff88f88043007c2dc805f00ca16a436d82e3010a0084457911502fa566c45c4021804216a403282e3003e1b6c00b92492b8a0b64022897b1231011602f85a900ca0b8c00f804300920b344ff8907078219b4140827b1b7500860228047010e0d0c08985a900ca1b6c00f85b922362194043808b108e12dc25a886722ca44f402f808505c609cc0108089115e233445b839b04d60e3416682af045e182450688b32ace0a72045c5a90686007c03286db00be16e404282e305b20ca48ef88ae810f16a400f8065223621943fe86db00be16e4042870123621c0ca6386030116211c16c80870652231c93a88b6810f021c0448359002e5712045c045009213342658e50810b411c1be834705b6563200fc05f00ca16a436d80870092022404288650ffa022c1ac801f11de22fc1a3837d0a921c0a00fc08b010a217c834805f00ca16a400f82e32a4622a200fc08b010a217c81680650b52011c024801f0bce179435f86790b6e142c45445b7810a21943fe80650b521b6c2f08703068e16da2f0c05f06fa0224043808b06b2021443280650b521b6c02485490b6f477c46f45498f320d1c16d931b0612133c687401f810a) (ReplayFast.packedGroup 6 0x98483e46159cd606b477b4145829e05340a28e768c1f187430a860f179926ae02a89aa945728a451581b1035a3782593c20d06aa044a58bcb1701ba03946de4b179b4e038478a4b0b82a6051c7134aff80aa03a404c4ac98cd22e123bac6890eea26ec57f4a8f8baa1a12360c14d0d812696225935a93430fc4807496b93da41dc19047a59db606b48014767a032162480e475b80b21d6a3b1c27d12d51d7e2be852a8eb7242c01b81e706411b360d981ab1c551b060a881451d01177e0a381551c5114160778a1e87c310049e34007a296001c05b42d589fa050209bc2d5026e14142c383e1187e06340d48c8c8a0b04dc16a85df0b02360462385891b1e101c9e1413785aa177c2c081370a0a36042c493a11b1d14162c085850b0e4e846bb413785aa04dc69085871a2d04de09b8505026e0b546c085891b1e365c09086cd063a1b0490c8c708d833514180814d0cbe194c3d081ad0356068c3b18d5b184e325c3d282a5031e341414b8c0504fe4aec843413785aa05342ef84db0d8236042c48d8f09ee31c40808d4527aa1d6c3b381ad035604dc6ad8c2706620ab467746c18b0a161c6bb84f7035e319232ec9a513410b5616a8cc1196632f454785df0e121c1c32f865d0ca615942af8969161611ec27b8c4f038e06ec6558c77054a063c653829706f62872248c15f0a550f862c38d7c85ab0b5438487070b02266416a8ac90b022c5c36083e11b1e10c46cb81890326065464b8c47180a124408180e1013e02e43a8875f27aa0e946904b179b2e1c2432e86530aae065422e46c182ce5092282c7090b021c1c4cc43e18e1216042ab8d970b06362216ac39f0cba11ec075847707c21b2c3608735159216045938b2d0b062c2c58b850502ce026416a87070e5d0b56075865f0ca60b5435389a9055d2c2e38487070e162c2a596cb270cba11ec075847707c21c1c329870b0b02356c59683a51a420e9c39786a7155e0cb41958c7119de056c4d44b2d9ab60e0c1d28d5b0e121c1c3858d4506ba325c054818311062f42593c65d08ee0f548f585651ab60e1c385890f0cbe26bc1d3821f055d2c5e27b8d55073632441ae8d3a9617157c58f4ac995920e7c6a74ac99b02071c0e08c650736323255dc7070e1215fa554c6510cb21172547ccc10b0632da2efc65d08ed0f4e2ef83d294df29bc5478243046a3e22547ca6f1f0208e47ce4a6f846e09141208f8294db0c041828f5e94cf054c5934a37848a55223d8d52d06ba1d8c3d8837e917312dc45c461985e61862517cf391c3206ac75e4a2d8dea141a510c0b3086d01a61c691df144209bc0344a2b9cce3b840d58df4945328a40de81a70372378a514c3a1034a068c6f54a23846a09047474a1f881612c22f0c8e7218905960b280f90bc1285625e85690a65282613085c10d02198a285c6d10a15281681490a92341022612f8088904741a481682e1070a208a4c8c055132127de0f4821493df00f49da41f783ee060221cd0cf087127b60f7822e825f04bc8b781a3035637e24efc2dd05c229324e5c9cb0aba158450249cb943a156c50849bb8dce1b8c3728ac6937328fc1708a4e93632c4c2ad8b1e935703b404c499992d226645c385691745176e2ed930c935301641268098801b0034ae683d289431a6486390c2893b128424e8098934b26942ae856114d9269653c856714dd26865448a7f0ab629da4ccc56b2b65264e6e48495892a09ec1408dc0892b12546db498b850225ae2e6889691a32344705827d1b3d25a62b285630abe2df24b0c6571a5d0cf610f86e70679250e2e683fb253d24ce55782db14b924be1bc8b1691e33da47da83031c9d22fe1c3856502e6418a44bc8bf145e277c3738897145a0b8c4f788f1143e2484acd8a1491e322fc51786e71e26449c50a48c585da085a45fc8bf0e56287a45fca2d117e27bc01489de917f0e3c45f941f141122fe45f8a15071e28b43948a2b0a26470caf88a28917f0e3c51687292bba219442f88690fda435439e855f283e282425e86df0a26460a44cc4bf117d21f612091549063395c1818f6e902f0d1c37087028fbf15c44b447a7812a3f72335c66b090a48ca3d0c10127a91e4e1b992df0da20bcc4be478d86f21e32304c0e50e061bfc30491fe8e87507c09e471d80b2079c2a346b38aba189438d871d100e49fa355c03d029a038c39b41dd84860772345c18f20a51916127831a8c7709ac1c682b28c4b157443b88690c490d8635983608c4b1c7431d870c8beb16e418282fb29a2174a259c1570e8510ee20d933d2309075e0eb816a8843031ca7a91dc822310841db406d807601046e98dc50dfa3742035c67f0e16198c8628271142600da034c2f311d1019e08894c4800b18943ef879280070b0421d872b13721b8c4a680030fc621948c2893323a2566c4b540038d161b8c4a685810006019c034806d00d612cc4b591d1126619d48c290ed254e219c28e87390ff61fe43c280050bea0e24111443b887625ac25987e310ca1f64256c72d023510ee21d89990bde24cc24b867f09b612b442a950e8bdf1e84145c7e3051510ee16087a70ce223c441087e70f4219c447888210fce1f5440c88170b0200ec020843b086e1914033806900da01ac020803d254e135c28e86ab0ff21f2c00284930c0a17ba3d0c041007a1e823d3c2c11266))) (q (q (ReplayFast.packedGroup 6 0x12ac2a18559059a0ea41c08d19042240dc35382ab04d2180c23c88ff07ce018a108d0e721da345c33b89e883d32efc0bb81e9093e128c4798161213e0d5409641e9977e0a9c25188f3093e10a434f81770e1204ac16b80990d3a33a412d81e90422151c47f930b050d0a9e214869f26a20e042408bbf02da1c245328ce9054e09a42a3855908d617fc3644a65883a2f047f548778ffa260a031c90f06f2299454a806314e11b2643b86c9121e132c3718b8090ef21dc9439125152921de4388877223e1cf48c2905f14bd0a1e2648286977f1c245df4d219ffa3fdc2c48f3a9a33199493c8c6f0169345e1bc837b1385345623c914f07aa180c4d786a7043e344e32b82b084b70ea4153825a8a731a2483285388123024404a812d11e502b6a0b80ad0335321e799837b099528361348a0c98fb10a438484990cf61164ab18c8705d5133663e84cd1d0534467f58f2f0b0a3fba67fcfeb1e5e16247f344ab895633fc2c28587202512ae7a38f4b0b063d0a253c4ab094e02624a1c23f1285343e2c48dd49a1b1c240bb830f03413416131803699ff405c2c4901a99f738240e18e8499f32be41718ab299df0c0c13e89c299d31a7433140ad97262f3408a80ac99cb19dc6724ce7882a10443534ce584be216a671cce3035a06ac70d4ce39d7e06c46f74ccf9da606b47fc4be197c238aa660c0e301ba370265eccbd1e32037c6d74cbd81c603746df4cb980020fec1f78d7292cb1b6ca40834712c932de6368c93034632ea23ec05500b611f2659d11d224932be33d95ac8c4b163439e8624995b19bc44b495592aa330a655c41f053e45ca654c3e5006d329e13589ed056d06fe0df8e02993b0eac1f783da992f23a423b4c85a0a2155a63bc7c707b5277e6428cc118ee07046554441888238024a2c551128924ce4ef89328d171a2c82842338466461a5fccbf90e09177e0a685de992b102ca2243ed8b5a0fb2260c4270981266e338899a89f700c427d43b18b820ec22dbc0dd0b6d0f5e2af83d683bb039c0ee495f8d0e257a136c70904d9255e00b8956928b1c244a24c919d7e3be40dd900098f33aa46488c78990b32540d481b5190932566ad81a7192d32460d781b31bdd323623783cc845308a41574c4180a631025b7c40d28992d765b78b5c90370cb41958e948ba3206c2e84c89a02e3764219900696d717ec2ff909b25fd2c2e5858b6a990f0ee400082ab088500e686190c7007131fe32b82ae98fb054c0a38ea698f3388c7a581ab1db117f672a8e4d05fe39021a8c03d06a107be02d85fd07ce07ba100c0f904011a6634489bb25da1a62638c1130439319e6388c67035206bc7364c719dce3a0c0dd8f4a96d72dac5b24c6f86fa2fea635c41510ad302e0ed8522974b106c1944b59974a302a2a0c00122aa2d641f78d6a899315042644c2f989606825d2cc2f1c860bfc71d43cd879a2e925bfc2371f2114ae041807f0a551dae239829e836f06dc0d281a31bc906de6fe81b71ce904be5bf812f0ed645ba633cf0118cb068c76c4c5f835a06c46f44c5788ea0a8c3004c559d06070c7034c519e6e39fc0dc8ee2989f029c06442bb8cae0aea212c463005e10949044c4b8a76155a623cc3d032e2aa2620c04f1d9930fe7d18f11035e3a6a61ec6510cb21162462c6510cb21182089c31d118a044a471c6d10d9e238a61dc90b063930c63958522985f302c18283011ea5309e2e18cbf194232bc6268c9d1a6a138c1988ac69763025c5d84c1f80a6013c73e4c1d812202342944bb1812614a25bfc12f1cd92d6e5d88b5b16fd2e1ea528bcc96ff2e1c0d781a31dd52d765ae8b7f1ea608fc7ce4b8f971e3d0a60dc0972579305e5768ae50c162ba260ac25713552fe69c28bf88e8f054c3a349ed849227b214cc6510cb60a62609c6510cb60a5a5b0c655243d2c2e308860b16c105165858144862751f4936401d862600740c14c1191d211e2605cf551f320c0c7224c0986f62732602c6931fe12a2e7508fb5066e3e121a4c68d069218445454bfd86f2243a330c2b30cc211e25fdc37913e50f1e1e38e2d1c5e0bfc7184bf197f62fc472983031ed52fee5f8830105fe38fa5f8cf611c920c147db4b93805a2e4a3afc4110ebd2f8e12589ec962f2c5c5f14145828a38940a48e2e97df014c0278ec8946718445194be5836a06bc7614b5d96fe2d72543c68d0b8618bc5434b1781c62c5a5f1cb1701ce037c6d64be1835a396a5e6c02f29c92bb6302861115d92ee60d68ed897632ec40d181a91db92ec673881af1e052d6e3498b5a8c372f5c5d888968c2700041488bef19ee341c4c58cc68c1b184c30d860d17992d3e5a7823d048a3df25d1c32d066e3e1a515c32d066e3c321d0ca2b07412e4e018818291c7047c4714b9183723b7a5adcb5b034606a47694b8f9e321a4c7a641ef83de00da5adcefd035e39a25acc04101ca2d6a514c04f16b10e861d08a291be6070c7304b89865639ca5c3ce6303523a7a5c2c1a3035a06bc77d42bf81c60afa585c14d16152dfe121823b04822dbc7b34b5d96de2d72056c0ad006d2dbe118936914dd2d7611e82451eb52d6e1fb915496b3014c0288e92969f3d9411f8fd0969b01641248098966f2cdc74383051d410f1e1e3830106063c1a59bc30106063a22599ce0f035a379a596c5870b123ec230ec65704d2) (ReplayFast.packedGroup 6 0x430410e4ba3980a3f9a381c6db262e1c0a591cb23163d18e612c8639012a0d62545c6e1189d0cae1958a8b1d560cc47c54b7f848a2dfa196c245047e3d72195ca8b065a0cac748481b9746206c7534c558da6141a627c6dd15dd2efe11d8241046a3d3a2efcfe5189e2efa036c5df00d9294e01b88f92539272e5298a7c8d83160c78b406d8d82272c0a58e24800701b400140ad82aa02b24e0c9c113a200a44df4b89971239da628cedf0b123bc2536ca6d1c7a0bfc7234c4f8b0a160c79544459fda138475b428983fa19cc14442c784c20b1c2224a47921e00a45234a5394a600a45214bbf9fd216247984a178b161bfc2408a16810f1b6c0434bb989ba138c75945d18cce1742222c683088a0a5a5c1c05500b611fa29cc4bd0a712b2637286e715912e06308889696d72b040148b7a96472ed40148ad89643280417189d695ff46fca94446388c621548c9433980522ac2006c33900192b2636d8aca921324245b94ac39fc63f7c26f8eae95532d241718ab0952b08b43004a719aa62f52532c4df09ba3b322a4c2db0a910d861b0951294ab182c5644a1f8dda0b84423422b84560aba418c8311f79173e76f81bb1cf1018e03185cf1e7928362f58ee1038e39824e5c5df0d8238d2452c03d24222292330c03b048209fc33049c980020ee455449b198e20c3410e497f807a00ec6d0497d84a20852494c50f125125a63528a1e8bb7176c62849298a2a2d2245bcc75037a303a43ac5150a1e29d2424c5971dca3ce40dc8e80904f221c5e68c3a8ecf2824130937a8cc3039c330848510dd1bde06f82410d9118b6316862b0131151e2a386f71e711d3e20591e28e2f102ca6446f78a8e3b940de8e048d9309fc3a7834e8cc3039c120884a80c7173c03146179e023b640dc8c9089773ffc76b81b91dfd0bae17584ba888b113409b84448c2b18540d386168c2b3bec0d88dfa8b9f173c5c28e6f036a399a2ffc6570d4d17ae0dd81c11cf5176e2ed81a703463aea2edcef5035a39a22e7c1a703463b022cbd2390c29151e2a38ef7034a38622a3c1a7036237da2a1c6cd1bbd00162a18005133215fc6ca45439302001226cc2652129133670e8ec103563cf2264c20d21710ac612082be854f1844344955d164621d41a1880b26060ea2143cce318aa560a0cecf271d56068c77640ef81de0df48ad40ef94aa0dec4e44005800a26b2061c2dd10b502f677f8f4903463b5a056c14b02ae39da005c153028e3a92002c00b000a505c0cd40639dd206e4742400b8016001403189691e0231947a5400580c60014061800b21f2344421880ad031602f4153896917723d2a05ec287007612ac1cc839d197a132413f89cb017a406c7e78751048222dc63c846d202102b625581a1093202b2061c005001612ac10881a1021e0ac40bc80c301de11a41c6919f00d209bc369869d006e067425842b18016001425582110342043c031904b056113267d98faf0b0a3c62158c00b000a12ac10880c303410a1e6ec8dd70b0a36ba061d41718f10016002872e815b062c9bf89690561001603180050afe12aa002c49905a619f40318005001634441cc80c3015a1c2c0ba826504de25f2056c0ad179a3252061c1a1021e0a1a056c18b01860ac4056849f06aa0d5c04c42b18562406a005c0630afd0016031867d0afe001484790f908d231e2002c0630afe344434f82d30d1a09cc00585c9247602b42668fcf20423ecc7a5901b170609042008004815b132432e83791361002e031857f0d3e0b4c33e868d04e655e44b48fcf1b2e40847d98f4b2036401c0a98241015a038c2008041001621ba266cfcf20421bf480d44c9a6de0de432e42a7854e400223cc40b08c11166494811a880b26ec38b43cf8c16243a1b7cd0f1b5d0cfe1fa9008866f1d9c7a642eb835a06c46f642d79e9206b476b42b18b2e397a153cffd0b0a3cea143c1a1259e0a4212ec5650ac6096e5898acd00522e62108c0f5189d08160a48e8080c71cbc480806283d309ac1c69454833b102c20283b680c7018c0ce81e9104e19ecab190911586108c22c817703160b345068caf11fe25bc207833f05d6044c1ab8afe83d3018c4138063033a424467f8bc10cf6558c561842308b21c240bb818b28d20b345068caf11fe25bc2ed840f18fa0bac1d482a9062a0dbc2f58d21070e132c7cb8f791f5e3b5472e8337060a173a0cec49900c50246102831a80c7018c0ce80910335077633b8cac812302442939417025d0246214867d1091018e0bb8bbf03d212ac67f84c90a86018c04883a307320d540ee82110cca1a6c9b5825b0a4e11d40d0841702420ee438688650fc6321c26c4211a06e1a9c13488ff0c520f9c143847883bb46ac37b85271a1902465df81e90956018c00b81770992156467f817b059a0ea41c090f9042225fc33286790d36024412e841d02de404c76a8faf203a13341bd804f123e077212ec9bb24b1084687c83810956150c0bb84c90ab205b4384825d055609a423c88ff07ce1bdc36a82d9042210747a38ed50356387a108cd1513762c84487409196d611d41f382b1045a23fa031c1e90956156467f8bbf02ee02445e0821107460e6412d90370d4e09a4301825911fe0a1c33082b507aa0f9c10f89af00c50a1e29380cf079d096e9b58c7f0a4e033c12583ce84232efc0f48cff1782)) (q (ReplayFast.packedGroup 6 0x171c2e087dd043217da248cd0f197a000402087410b4a452c59c8c2117ba308a128c65b0ca20a4c00083b90b822f1206ac0d5046e1944128898d0922339c14d44918cb619440ca829702ce073428685590da217042e1862f08ba0c84309876301de31a42c6872f074a204c3af93e31016272414a89cf138619ac4e6445d8da217042e38c370435094606a823704a21244328845d0d4e00041dc85a913fe318a2d4c18f1919094606a845d046e0a34128823701aa1cbc14681690ebe16a42dbcc8b033116a606a82370b52196c328829301aa08dc8e280c117f109461288c13017e063c8e288e28b53104484b445d846e0354093c415246218d206ac559046e263406a81950cb6194414b81cd0da217042e185c7074a0c7410d93e3135a049c3098763073e1174240858f101a40b42d48729019a4494604890e8b533134000445d935a00041dc86590ca21a9c22e872f052a155c99b88751b21049e1cf821915e1035611b80010772049c14680d5031e27fc68840d58ca2035411b8127051a1a9c0cc844d01ea155c2d48527019200ac1e6868b028116a611b8127051a194406a86a70da20c742e08bc3063211bc571428d93421cba093c2370cb6049c645846f07320aca093c399024e11bc00083b90b5230e2093c23701aa06641cc865b0da21944353872f024e0c841289101017e155c47193372665049e11b865101aa1a9c39781990732196c09380c125b20aba093c6c32b86155a06acd0d046e00041dc86d10026322c146831d27164f8c06a89ad024e4ef4669827b15c10a362e082370732004c68686d10b8e186c17a83210fba26b41398b39051a16dc46e461b8b86170463e83148b6f1ec464d8c748b5322dc0d381b118190a369d18c2a846f169c2d181db0aaa343c2c080010b82170c1468705031a16a469383a3046e32c45f48cd518ea330c2198a99013e2c2c139914c846f2a4c6938d0f0b021b4406b81d30ede164c1ce914b0f2e16dc30d8a99063642941e682a3046e1a842d2461b84e64f7461182f517ce2fdc1ae837e8b6f320c0d48d42872f335400083b90b822eec5de8397125a16da2d4c705131a063414685550b021704482861b0b522fa46528c75150e327c37b8ca08b532a4c32d8651052e32d468781d30ede452c2d48889151a29bc2d2805117da33741a78c7a91132a4c32886a70cb60a5c65a8d0f00020ee42e085c70d76429410d8b5d12aa26542d28295119a0de4444461b8ca2241432d82970b0200041dc85c1275a184c30d8c730b26119432886a7196a2d6c4cacd0f0b82052c4aa85a50f5226522fbccad0bee331a382c28d0aa21b443828d2707460c7462d93e327ba33542c9872d073a262c14a87a1036a3572382cd0d1a1e160400080410772196c36885c10ca2171c35d8cb5052e2414382831d04362d742c9872b11564f8c30d91550f4203342b588ba8e0b194448286a70cb60a5c00083b904a233544c5859307321e840da8c388d4300042e0805119e2337c662899d19d50a3600086d10b82170c2e381970e0a1a8414683210e5a0e8c9f18c4d852a36442678c488e0b15542c98581120a31342938704989b32d40cb8d0d1a1e00040208273279a01d406a9155057e014466e4c3784a20c725fac0010082035c8aa498b939200041dc85c10b862eec1cb8d4916162d8a465c7691899230e3d08d4291571b4418e93dd139200041dc8cf7186e33345fa8bbb19de342a3d0c0010b82366c601898b19b10e5e0008ccd0b9a352218fc05b00b2015c36885c10b86316c18f93e31156230c465839718a6348c6a487a1189108de11b82450472337a11bcd23046e33c22dbc0011a922fd464183fb0b6d16a60008d3317ea16a464140c18182063c47145a18b423212464c5532bbd23062b280cc8c8f17042e188c10c8e23223a3c001008232ec3a38d1c919b1b442e0831b0c2642943b188cd0d262552634c27b04fe2faa631c5c70b8a155c47f819897f3149c5fc4c33829a054c619475da7d2068c85285f198c6162463441279a1e000402080d727464fa46698103024e1d843ae877d0be208f49f345f18be21d0264dc1a727d12f1664d8bd7178a225a671c05700aa0f3266ac299000217046714cd399aa16246694763800217045fa8ccd0ec63522688c6590b8e17142ab8c4b170623fa664c6c30d9e1b4435d85570af6153265ec0d7193e037c5f44c8b9896063c4e444fd89fa04fa611c001278a4f5c6454c21a7e22fa2607cc0f18421624611425180020ee432885c704a241f265ac0d71962039c64f4c4d8002170449383c11281081610280008b4b0004020874122aa452c6588c750b4a2fa25decca502aa34e25cacc4d172a08ec664414b977a052a549ccbd152632d2687c00107ee0fe46ba4d0da79e4f62679cd951af6161c65d4ce3993632945f4898b198520e63288838997b055c0aa8ca0989b2e54679414b996a052c6264cad847608d466244b1810601f42584c918a460012632c5ed128d12463288490983f020c040863497df014c0278bef183e16247654b91848a08dc11e8f50892313cc6738490833b06746328b911cf1321e78f83311e1d31f604a809706b131960d681a71cc92e8e5d18fa093431c8c1d4420587de0fe46b640ad87fe0ff44d0400b815a002c1028f22989f306ca1a4c05852245b414b49f793ee) (q (ReplayFast.packedGroup 6 0x55406b800107f6010436186cf01362c2c49486a5099e122c2838d011886250c12190a519ae0bd49d687468027004c0038d988027004c0378007272226b203cc633183e016c02c8057000e170c6cc8ced1ade22f4632406f80de16b403c409b8b8617045858b63140e2da203cc00700de32ec2cc8d95275e0d4c0d78c6c80df1cb40038cbb00de16746ca807908da06cc6124079800e36542e185c10c5e36646c386c30d9e14046b784dd0ef501be00385c30b8218bc6cc872b019a32ec6c3815500020fe40048581077230f42da87a90ab21194636806f009e0f545fa860f047226bc5e5406f800e170c2e0862f1b321b0c3678507117a4ec2004c06f000f001c04180090536001c3198009183e016c02c80810cb61b442e086510b86171c04d8193032a06241b983a7052e085c19086130ec631a4077889d1e664a82004c007013601fc041852d000e015c02a80c1000e026c05880090cb61b4403c87230e5241040128023010612c49df88c880f3026c00380b10e5e01e44308c4a80f3338c0034009800e026c60f808100020ee432d86d10b8219442e380090d4e01e40cb818d188e0dcc16983a3042e047a03cc651000e307c00486a70136015c0a580b100b632e400a8059009600040208c8b033201d4191876107460c7a004c007013602c402a80570cb61b4439780090e46410405c83a300f203060c683cc8173015c0a58c1f00b6005402c804b00aa000402085c1274e2a1c2a085f10356303a058cc1f00b6016402b86c30d9e17042e187350a561da44a9893d1282251c30393ed1a69026e003805b00ae1b0c36785550b261cd440488ca801318cc60f805b00ae17042e1894b132e269c5038b8a800f0354361809b046e002400381970529002635280088137001c0c980c1000e035411b800100820ee436186cf0cb61b442e086510b8e171435d8cbd031a0a5c2a68295076a0a6411293ad20fa086c84d8a9304620bd40948557006e02c4218809b08da32e42808b770e82505c146874522961dc405c8c2703a616145ff42258cb6194414b85c104a2184c461876318d2225c11289ac8533030400982958da21aec36780d50d86001c0c6854d046e27242ab428d800201046cd8d1f07c23632112c00127da16145ec40c1832e001e06083a7000d030600380d5046e1b0c367865b0da2170432886bb044a0a5c060845d0c260c843b18c690f4226340c480ef0a9a0e949f1855f138d030632d8651044a0a5c00380d5046e1b442e085c30b8e18bc3ee832100260e944e488ab131a03bc39480cd0aca31146818cd91a3e300c0608cee844b0654003c23701aa001c3618d9304330b3439740c1800235fc2198c028013364c39740078002010432d85c10ca203041128297197a117412886130ec631a444b800907f6032c10c85cd0d1a2fac61682c3029a1e2c0039396801331a40008cdb1892301c2ba823b001205341df89ee844b030406a82370d861b3c32d86d10d76089422e818f220215342ab422581821aec11286d101aa08dc36186cf0ca2063c2a6828d27c6196c32882930da20c7400083b927be0a546838d4919b60d3c13d887e844b1b4435d86cf01aa1b0c0c7854d018208dc3288225051b1a9c2268556844b0354361823707321c9439740c181aa08dc009898d01821b442e385c10cb6194414b87dd0642170c317868d0002010411288ab27c62e540778729075223040668381197e340c6bf84950c8e30cc1fb93968183004c36886bb0d9e0354361818f0a9a08dc2ab89ad01820c949d242258b82170c18a8409275d035606a83a701aa08941628a98844b089414682990da20c6c0c690a519190a6614680d5044a0b4459a8c5b0d4a0e749f182951986357423781b11851089606a83a7131a035411b800107720a346938079032e0634623822525722a640958883059e155c0588001077215dc23a8523082d089600083b9046e03544c6828d00f2311c0c681971a4e047c6428522823f0a6466a86d10636047c6a4832d072d047e3ae80ee80f3349c2db8b35073a063c11291c50d9e1b4408f807907990d3e6a48cc31a46336c6248c9901ae30cc11e88a4844b316c9f18001077217044d68225167223741ae8c9b17ae295a146c3a301a908969f48c74840b05a44c840d581aa064c10242198b82170c44b8a07146628c2102c0d5046e00041dc86590ca2063410283b50a464f0c6238ce70aae5724397420581aa065c65e865b0ca20a5c0c6898d046e17042e38219087a11ac102822515260a34346834f043604a423780b0869f196c3288297000201041dc85c10c262e543b18c69112e21bc02989fa844b08dc06a8197131a063410c843d08d6081465e865b0ca20a5c00080410b824eb435182510c2631cc3b18c69044a1a34161886f0f1605548a58c8f069e2ffa112c46b0d4608140c68197046e1cbc39184910862169442582248923063411b8cc8887b1944353828d0ca21a9c32d82970b824eb40b08613131631cc634872f0e4610f4248814b021a1d0a21ec5c300a2227c44d9131114508662e085c30c5e1a7c32d8651032e0a5c2e385c10fba170c3178603031a1b4410c8a9306362e54248805107521ca41c080cd087a191c487889b10d6263a10cc5c30b82194432d8197052e171c3ee818d062a1024351821909221696232814a8433) (ReplayFast.packedGroup 6 0x25222d4c1db02fd169619681408a0b11fc28284768aeb1a1c52a456f8ade2d2c39583388adf2ac43738aa915ee0ce449389212b362cfa2a4c565070e0de4022878d10be413219cc33914be249c558856f16960e445a4854907062bdc88a956f04de1ca40ba81790d8e2d1c01b87d910ca1ff43749483168a180c1f385fa8a932ac42b78b4b16920ce452f83470e522d1c3ec88650ffa1524a948b448adf2ac45a08aa907121b9c57b9127222a05b495a8b3e867315bc5a583390e522d1a19ccb490ade2d2c5a089290aea0e3c19c4575968219a438688690e7a217c86a91c3168a30c4a3e85590b1a15ec59f85572052069c7fe456fa4922aa457b45678db64a1c94890668a9b201c39e87f1226a499c2c64543999e3d12133c2671a0915061bd816e85372cec1948a9a823f092c15740b9853615ac2b68b7880c7018c08f80b886730ce457b453991d220bc01b452b898608b406544b38e5a10aa257c38721c510ae395842b0aa21554257859309662d448c2885f205a49dc2b68b79051a13ee1c6911523be09bc0ba817919521862259c4af0856169c2c985510fb2217c816805f09661f6442f902d00be21943fe886710161ffc3348ad715824dcc1c084a90a562b4a259cad723122a8a257c42b0aa22c8c21585510aaa2d548c288650ffa1f8c433880b0cea2ecc2c985a7176a2b642578b7d096614ac5d744b3871a12a2257c5111e52531c40b81210686221c53f442b8856155425784b70ad6566c8fd86e71579021e2b58086885713ec2d385930aaa12dc215893516e22c145b986690fb205cc194886710ca217c40590d505a2530c50a8b6d083247ac5a5442ba30a21943cf8867101645948fe925712e612dc0b981bb038215a459d8b3d16265444598842b09662aba215ca5d05a2243c8f5932b0caa10ac21384c3249d14ae8f5865500d113ee2aa84fb16e22dcc55f87d910ca1ff43f684b71aae2d2c9248a6b29064a5428cc6030a0349d45b644fba22e495a259c6e124f912be2b591fc865305cc16e83790e1e0ca442f864d248112560b6821a89231a246bc448f8c06182c3114487964227a2238cb030a222bda222cac317721112230d5a51075000600089f6858f0004163445d800226c2221c0011f1910fe0008ce8887b0004a46442d800232aa20ec0010ed501a60008068882f00042f0440980022262033c00100cd01ae000806a87c3000422143cd800225e21dac00116550a7e000829e876300044bd43ab800213ea1cbc0012b210dce00092e486bb000481b43538002523a1a7c00126450476000811c866b0004238430d80020c32187c001061d0cb600092e6864f0004331432580021b5218fc35506ae127218acb6b160d0b463fe86690d0e535c89891c32a52182c934823500a2146434a832705a10a36146811a85a3039c25942c38fb6513a158c02f006a10b4318429b976615a45cb4299885211da14ac389269506c60d88ea284cb12bc44b404b8cfa0994025428d97662b541718b1a844b470c26e822484a315ac037423795fe089636e8200843715ac88542178a863772100c6872b5d07be0f794dd036606bc6f641efa42e3d220dfd02d0ffd06f60e381b51cfd052e2e781a9035e399205cc063017228345c28e66824f2f8471c411f836a283206bc0d7023e07040da81c91be5047e06b86151dd206f470440d781ae047c0df8ee0823f06a40d98df481af185479e40d58ace14e2061c379018503362c0841c819711f464b40c1973e21ea05cc1a90bd5026e07d89688113158c91240798db62a2a03ac43f0e2d01be88e9083106d012e3858792802b258c1d840138d8e07ba004c1530561001e33b808880030004041807f002a14b403c8001802a002400389810002004c0b386510a5a0e9c6734001800e049c6cc801300020ee432c8651009606442308c010402026c2198d7a8097001c6cc83350026059c00083b90cb21704621920b246214b429184550822136c6b78c3d1af6026c3d48485090e01d45d3811b029e22e43b6857d01990026009800700020ee402588c503220022025c0071302361c00a80130096366400481850322324c05c868d074e001c6008d3f1a02032c03740b98b8226b404d87a909162ea4058c55f23f9012e0038d87002600042e085c30c5e1a3400481850322324c600809f016235ec21980e128461d543de804a8163001c69f85c30b8218bc34682d1136e3404118806f81be1b22025c00107f2123a00ac1db0027001c65d801300de01e400a84db0a55005660f805b1972015c00a80590096001c000804118da33b46b78d99028e08e41d585ed003f31dc39b4013800e32ec06b801300de00041dc8523241648c426d8ba1135a007c04c8455082235bc6bd8cf300a60eac8e28c6d028e01d461e80b080eb014c00080071b320fec02085c30b8e10cc4508c010f8e1cdc1178074816300040038d991976035c1dc86510b8e026c058883920f902c600083fb000e01041dc8a0b19ae0f0c11f91c0803f00040038ba11b320fec02085c30b8e050c0b1816902be310c68e8c6d020209142b78331045e33b2009c0010772001c00988c51b0e133c6219377127e007c65b4013802602c4003806f0b8226b465d8d870b0a000424583c123fa26045d440b1800e01bc2e185c1135a4e4465d8d870b0a36542358d6f00a6))))) (q (q (q (ReplayFast.packedGroup 6 0x894394811b090a461428788690e7a158c2c542258e521cac1c889ad0a264614433886510d21ce43f6873d044a162c2428843155508962ac8361044a51f448742b58b2a0da2131c513203d02fe13194de805f00bc01580bf05690d261a480b480b301647918f210b063c92265c5810995001e1c3800686c707541b146138e5a12aa187c3a5073e0c3a2d3c57305530fa415440df99823c6c06f8db08b270ff4200900a8a43057c29044ab8b26169c2d585a30be10c9629184aa803b00741924209803a08222f8c01d0c250da600e83688b8700742e14417803a105a29cc01d0a710c7e00e831e8857007421544b3803a12ca27dc01d09f5012e00e804a856300741584165803a05922e7c01d1821173600e8c908b8b007452945c1803a18b22d9c01d104d156e00e938c800b007400244a7803a129a2a7c01d296d153600e8c3a80d300740344545803a1f7a29ac01d18c101ae00e806a8a43007441644d9803a1e3a1d8c01d0761131e00e896e896300744b6426d803a09b2252c01d12ad119e00e89448847007448e4419803a24421cbc01d120d0d8e00e92b08673007448042cf803a23fa057c01d015d0ad600e88fa8447007447c4201803a23d20f1c01d059d06de00e88ee81fb00744674099803a23a2041c01d11cd020600e909e806f007401b407f803a026203ecb2d1f51017602e8a2b190d01765c48e7a80b72cb47d640598b9a173c7e440578b0244d429a841b06710156334870d10ca1ff4433880b0e7216ec343860b2262470c36e94d72a5201542f8869502ae1064a07864f0f02078c11140558d0e182c10093350d29009e78d84a51e290096997870e804706bc701401d803a076c3ac805500ae169c2ce8c78803b00744d680270eb212040118559004a2c344a94025804e1b940118559003a26b42a2875909020094258858b101a40b438d83810a9d00960138715036d008e00e89ad0a8a01fc3ac8363004e015402b856503de3b5c710839f03863ffa00ec75900ba016c02b801d1082140a00ec0270e2a1d6424080590ab200740e681db0046009428685770a42218403e858f101a40b489288791261009602c80270e2a00740ed805b00ae1cec2a68025004607342ac87590902218403e858f101a40b43bb407d925632cc4bb40258f561482011c01d03b60ad200ec573056a1d6424c85730eb2119c25880fd004600942bb81830e16312c03f807d00aa015c0408083003a10fa07ec75900ba15dc013871501fa06de430872e81fb015402b85c480bb16b42ce85c0804f1d6402a8057004e16742d385b318f1009e3ac802709320ad2013c02700aa01744de89890eb201fc49d8b83085225c4263895b01fa1702013c05d137a15644c487590902009c02a805701020ad434e86a50d3e218449d918510ce217c43490cf21aa1cf42c7858b039a144c4ad857712e244ac20d881f28ce249429a80b3077213640db81a520fa234445342b58e5e017602d8059004a008c02a805700ba1cac3948423112a1c8c0c183a1074e0ad2045c08b101d01761c9805d12c20e5a2a7c05900aa58222a6c05b00ae1b1c62a45458916143c4a94521a1ca15fa153c667054d142e214854503124ca224ec6f109c90c9e36d932526e50aa624e82a913fa057ca389274855349d4a3884c321ca1bd4aa082a908ee08b447442a9a4ea1a7c365927521ca54343d3841f0cfe11fc1548326893b49d420a90e5049a1bd4aa08521093a2cbc04c450590aa1412263c5130ab6463440190d50fda20347fa92a8894b161c3604463892e118a23ec54d10d10ece20f83b2864b005c48583248847015402d847d111e12c21d9c683064d0d86174855b16350c4e3728a8284cf11940cf41bf86f626fa05ac1bf14b602d446a806884130e34285919e837f06fc53e817304122a742b5927a841308241bd89d1016a1c1c1c8888b04c20b141e68313052508260df8a7d04122d0c0b98a9d084606fc53e817f0d1a20f4397885f21aa41a489a836114ea0e04a0f4209837e29f43958b43153906fe1d9817f221e0ecc0bf855104ce0ecc0bf872d023608245349185037e217a104c4a5076605fc8e8934f14ea05b40be910f14b615b41c3909904122742252c3b30ae205fa211c72902350ece1d98a69230a217c81684230af6129454e4423876629a42118a9d230a217c81684a5a902292a211c3b314d2108c47e8a748847461443287ed0112292a1d9c5810aa60ecc39791d514ea30c42b1842310ea406a211c581076615ec39743b38e52154c8298a9d0b02235453a88a9039a3242133d05314e9082605a88d50a9e108c0ed86152946031c5cd83b3098e23fc25282670412207230ac423255a4d1a309c42b0b6917de0e081bb1d5517c612082450d2d13e675b81a31e610cb619684f9243117b633a8ba4861f221c0c29220821b043409e9437061d0c46188824688d31134234909689df0a445b08766861f13bc18745eb882626a2234c46906a6149a2f0c25911b1173e2c48fcc8b9b161c2c28fc6882f105c882839d04dd105e20b85c785e605d48d743698b2212ca143d11110061f8c4898305207104be33a870e803b04bc1438369003917162ab812e865b0cb48a940fd882203f22e1c4b30b69170602b91768b6f21943f18867219e459425b867507824a2c42e903928ce4a24268823f07fe) (ReplayFast.packedGroup 6 0x328c05b8d3d09661fdc03b4155824a328c0aa8c19028204540d28c8082ab049465182a51a4a050408a81a7190104f6059943881e7049465183a31a1234c40af840d01e6351c60a8c190a5213cc09740f382be039405b85bf0b7a09141ff81551996093c03f89ab01e630645f9804d00764b4c04e81230e6203fc09e4155848a00fc0919405282e320461a8153872a0532092c3a31a12054c69b840d09b206dc0928d4716fe093c6708ccb2432043601f85bb0b72043409182270f99054e07b815b0746342469885bf0b76054c5a6807f19c208c412b8d4702921d34414415387fa056c2de85bb081e100c6a38d2d029250a44144151881603ec1a5414d8b7e16e41818202829316ec2dc86fd048a1004310414787b234b209bc68d085504be0d98d40824b09240db412389ee34b402980b7021a0fd4a1e410d8b7a16ec26d84f71a5a0fd41ed4105846a08e467a84d91a8d02de05b8ca3028e31640a68c3502a634240aa8d3702862f7c08640b7874a34240a78149186a119462c40a19fb23aac0e28e1280c305b487d40558cfe0822024c0210e5a0124010867b0932015406382d32afe301435340558092008429785c9016e26b424c867b17820154433886510be1e243f190d520d202842ac89992692018492192312725028625b85330a62193408283b913fe02cc0b980a114b9041625b85310c9a134424583bd167902de20f83b481430a244fa40618932107c33d847b06ce04dc19a9363057644340ca85de80ab2f0488d402180aa00840248061167648ac4fa854b0c222cf2030c70b00920dcc02a8061096e16e40508a3b15ea0df488c854b2672180c09292751731028625b85b90c22231c2a589e680c312dc2dc8a390236411c432927115e5015602a8a890042297454d87d910be43542af911720510156024805515362a7430885c912ea2d9c36b8a7703ea0ee417385730aaa18bc7bd4055953a008452e870b1536235c46d84b70b9201242dc85590ad229dc1b982e723262a5caee83d500aa1b748988865154208da010c021153a012e0148a4c8043018425b85c90b720b740258a39144a26d4339837704be1c3c2a5802116ea4bec082886710ca0efc122874b0f121e6437d832f05060d44185406186b60124030866f053501863338173255e4a945448bc70097199c19440498142048c25b83c1016e0a2c26884d70ce2012437c85f50096459494582fd121901260248bdb0142048c25b80b70c06054493a90af1731012625b812301420f0414584d70ce216e402485f50096459494582fd12b2219440a404b90ce04ba024c0b70c0a01240308123096e0284375815115e653540b6804a824b281c5ed406182460a2c09180a1096e01840a894d502da44441e084d709a206ec3e890cf0f8a219c092928a83770f04338841b086a266c2c181db165105461e088051006201c8b287e310d24a2c26b8125860a04ba091c0b70142048c2e584b70c0616e455f90b305b64ce4092874a824712dc05b8603014216e409187e50fc21f8c8b288650cde174c38782f902a21d2a091c4b70c0616e426b866f0246174c40c87c510ca1c3c2fa8151957e4ce4092c6eb0a022d2a091c66f096e135c26885b9060a0bf4387886512b21be45b9410586f24462030c0a10cde0ca2024c0a1020a018402491d3144d018608280b70c0602840ed806102460a1c2b48a1124ea28d43038a3a824719c438785ed10ce21940b690cf0fc6266a030c10503b602840fe8061115e20840b687d50fce266a082c0a11406411c432879906fa2afc2848b72816f049433390b3016e12dc05085b916e64c2455f40b78be615a4050841b020a1204092868d096e462c28685f30ab202dc0ef848a816f12dc45985f32316106c08280e1090a0ff442e881921aa535441087e7207205441e08123013e12042ac871f0b7214743fd87f30fea1f3c3e3914b016e07040dd81ff04421d2c16d82df047e0f741d689030e6108fe42e88190cce08fa110c85d0a3a1fec40c86670d1a1ab42f182210dde08fe343883504ea534a110c50d068a51440ef898683ff1f1c3ce866704f217d417d8301106a1bbc1ee833b075a0144398822100f507ee2b985a72655049609281ff0e5a2dc2092c1ff024a122c5b9412583fe08fc5af8935127212dc05091f516ce1b5c89b919b10ca07ec1df880f0fc6162c26980e5024a450a11fc55f16bd07fe050885d0f8a2194823885d1166206486a94d5096e17cc8c5841b020a160c1fe80e1278a1d543de8492814329ac20d84b706d216040ff8559014222cc42e918b020a038440c88210a1a0ff424090d50fce535481c81512a5a1d843e584930d1a077e0ed85f0814329ac1b480a110ce47d2050c6710782106c8b290cf251610d4944823f01c20ffc1b880a104ee4b240ef4371878219c48679289083610d407091652516160446b88db0d1e124c8b087d7229605443f087e321aa2194a61870f05024f120a8c4b7078240e40a884d083ff555c88841df83be09dc0ff436986d229ac25b85c90a5e42b48c5865d0c0649d44d94369891602d218ac9ad0abe158c18a427184e205e41b8436186c22c3a112c72b044a0da47c78b0886d31ca4112872b06d212147c78391162246144af8869121e1cf4a3e85590916162a1b4c2251f1e2c3a174c2e916350896395822502fe)) (q (ReplayFast.packedGroup 6 0x10340078c5917be35040e281c718323494155886d289a0ebc8c8404d809a328c038800f18b206e41cf8d2480e332040c48d3c809b34c41fe800f18b201dc61a804d035e3502026c03d001e31640d5805318321edc02684751a5901362de85bb09c20f6a015c5bd0b7200ac0268d3707f2133c1e18c3500e2013469b84cf186a34f40c980411945013601585bd0b72023c69884110136328c0b385af009a0f0c21885251a7a06242d0404d811e34c4208809b1946059c07c807f0462007c61a83fb07de01346a38d2d0f0605942bc87791a120534665409b811e0104698408f8b7a16e401583f7078610cc5f98d3d011e0654651408f8b7a16e401583f7078610cc5f98d3d001e31640c7807b8346320200fc01f194601de0078c59034634f40c68c8080e334c42198bf3032e34f2020c00f18b206ac0d780d9183100ae0158ca300820fdc1f78d3100e234b203ac1ab183101c60078c5903560432020c02b19461ee40208053801e316402780b7035606b460c8d25054a33d4071807b046a0ab4670402b8f7e01040298d37099e00ac61a40538f861e1402687bb0ea21ee43df8041001e316402780b70b7e16f40298d3100e2034c07b80eb01e201ec67a8c1917e60414120823b017602746708d09199609cc3988311020230d2038c0531a62059c3e18785009a1efc3e380410b7a16ec0a387b90f86003c62c804f016e16ec2dc840708aa08c403d80db01ce306467a8c15169a0e5c1278d4719c234241138cca80a7059c20885d8809b003c62c85bb07f20fdc1fd83ef1a6e34c46a38d2d02ce03e42f581650af233846848233199500ae0078c59009e16fc2de8191030a2fcc640809f02121cc200fc1931a79003e07d802b001e34a42dd929909b601343e48c9d1a5a13dc00f404d80560e6c6408103001e34a402085bf0b7a133c69b84f71a5a014c69e8733013e06545f9402b994600ac69b93f70bca32040d48d408057119461a800f099e34a200fc4cf1a6d003e0268d31003e003c65185890b0e34dc2f28d40801f003c6408465186a01c467a8bdf02b64a6490a8033006200ac03a8d4700ee026c684854d0efa3ae43b0808e80eb4a6426d815b003e119461a803d00e233d40268d3101ce16f42dd85b904860ffc34981230c3e34dc41485830f8e35041ed84fd1a59007e232804d1a6201c467a85bb0b72007c0ad9299242a01d43ed877d0136351c12183ff0d26187a04dc02b006200cc61a8bdf00ee34242a68241029a3ae46654075803e4854015803100664a640ad800f1902119461a8bdf0ec201d46a380771a12153475c808fa7fe332a03bc4c310020bbc18686f524a101d63fc801f2532136c2328c35007a01c467a804d1a62039c05b824307fe048c69b80770b5634f200fc07119ea02dc651801f0ee6004200fc04d1a6216f43e0801f2432136c27b941d1a59007e3e08465186a328c01e804d1a6201c467a80b70b7a16ec69b83fd00ea34b400f83db1a12136c9994075801e119469e942708a60662007c465186a00f40388cf5009a34c407380b7073646dc9fb90f91946342469b84db0b1209041fe80dd0ff61fe43bf87b5001e0c8c0a681491a5a01446658d4719c2079ca19404d809a34dc03a8ca30736102c8a98465006632541e58447033d01d60268d37039a4fdc8a98465006632540cc404d881601c467a80b7015e328c03a808f01360574684804d003e13c4696401f8482038c02983f3003e143c43e404d80e233d420580af00ea023c04d815d1a12090465180e3016e013460c80a31a5a014c00f84dd01b311bc6a040a3821a01365f9807119ea102c0578075011e026c0ae8d090482328c23280e3016e013409e814109b6007c696846b025d007e2de85bb07e6007a04dc46500fe41c407a8198811f00f401d8c3517e6056407a807e80eb08c4049808f015e328c205807119ea16fc2de9071027604fc2328c8101fe045c26d8c3500ea00f4684853511be351c670840100a2026c3558c1901461cc2057c40b00e233d405b85bf0b7a056c48c839b01f208c46409299242a119426d80ff022e30d401e80751a1214d446f8d4719c21004028809b18320364051884e813716fc23687871a5901d661a82310b7616e403a8d4704a617ac6658ce106062c5203acc350056136c2058bdf0b7a16ec2008149105220ac3e3877907b605346968d3d19960eac22383d280e303cc20580751a1201c4651815b123202bc118824f1a8e332c04d8d37029220ac3bc814d01f7119461a409b81f6504a038c0f300ea34240389417186a026c69b8521280a08c41278c8102a6332a04dc0f3039a026c69e410d88da306204dc50d088e12cc04d407181e601d4684840b01f634dc03885811a7a111c04d40fb81f6057c29080af169a08c41278d4719c20434665407584aa0542038c0f309b6073403880dd0802351c057813900e9037628680b700ee12cc69e407581e62f7c1f98d2d05aa0ebc6a08449036601d414f8c1880e31434079840b024a136c05b87fb0fe645443bf87b50f8e1dc40a48d4700e201cc0e94071986a073407985bd0b7606941ed807101ba34b40a68bf3075e2694665412589b603ec05b81590ab602bc03f8b4d1a12351c118824f19c2332c0868d370dfa1004161814881e70494079815509b6328c6988d370b120ff407281a59a6e) (q (ReplayFast.packedGroup 6 0x2d451e8a51037629640d28133036f1f6443287ed011106c60d880b5034a122c51e86e1037e06dc52c41bf8cd2123c99d41b1816a069424580290362272c0dd8a4923862d5c52341bb816a06de03a8729009506c60d289ad016a00a403a804b02e6157c4cf86690e5229220d2c0b500ea1cac02541318e5626b205bd0f925964ca203ac0b5026228f403a848914a101d605a8131116222b451e86db0e2a01d4acd89cb159e26b424594810aca23ac58680b7122904c605a86db05c604c41c3959b13962b3c522856524b22c3433a8677090228fc84889c082631c5405a804b05c629041c39163139612d428886db0ada1c6c43988710fc61fb43fe911f09ce2134a6395ef230a04c412289c1147e4b74a5183b909a9012e0258a5c81ef03dc2fe41a39592430a081c1030376068c0d889e68207040c4ee81b7092e275c0d289e30346279c567825113b506c60d889d8837721c488f81ba836f068c4f381a513c6040c4ee81b713b22b3c4ed81a913c21b8c0dd885f205a15ac41b41bb834a1f644f141b7834a278c03281a313ce06c60d287ff13c506a60fd90e507d215cc29541a582061cb44ee41a382061cac4ee410382063e3c0d1410393ce040c4ec81a513b606a44ea83870362154c4eb867521da2d5c4f041b1834a276c081905313b106a60d2912713b506964f3959b0db62792081c1a513ce15843728881110a143c45491db0206162c3f690f7035a1c6c05b89e4834b17a44f341a393b21ca44f181a313b627942b186df0a2611f43ec41a393b21ca44f1856318621f6428788690af61cf480d905f0aa612144eb407d80fa068c6dc827b1b65068e140827f1ead01f67b48f9f04fa371a02dcc511ddd009e013805b0b0a01f2024c0491521067e2b1855f16f5065e25a8a1e832349d455c416789162eda0a6c14d1cee37fc0e18f1e81071d5c1f3808282cb103c75a415f8d12118434a40d98ada15ac06c415b9702286a009c0130bf505662ac84fa8123106c1dd9256805b00b4048810d02c615320abc4c1006d05561c6851681c7038c133415395ea28ec4d18b3c812301fc086809082a3180c308923b022d00963348024829f105420985f0829b2ccc0d581b0829341dc3148627021a0c620a3c189170d04f634685f0827716242c38693203d04e6116803680b7016c78d412f87120e1c54f4125912e012450e412399f22d4a048c2ed0121045e0918125022e2baa092c1250e522b9a091cadb024a2b9c091872715d50496097813915d6049447e8c30824b04e45758ae9024a2b6c3468391025e23dca3e86f315ca18bc562860b0ac6098a097c13915d61c8c2ac8ae90cd2049456d941f0af62b1456886df0a2611f4386412582721cac575412395d2048c36d959b15a1048e09d8125025e048a09dc56b0ada2b445678ac48247048c44b816d06662a9a09cc11715b604e4568856b00de2adc24b916323da2b14371857324a62b9209cc689025e048c44b8007154d04be0918aa7070e045c56d8551255e414c55b8ac50cea0c4a092c1172aa62b6a091c11711da2b6a08bc117154e048c568817d20a22b142b086e5115217a40818ae70fda0d3c87b81dd035a4962091c117154e15740918ab72106445c81f4123883e045c55383b5222a12540c041178246045c55b4123917e2b442a983870aca57fc56286e50e3621c488f95ef112e55ec2f48180822f461442f902d0aca22fc1c3804509d22b441bd8ae70e1210a41a98896821b0d5c1aa807e821311bc2368502820b0954322410390ca21cc81e41018fc21f8c8168865207903fe5d9804917a503ee0ab814f1cb903e613082970ca613ba07bc9f11eca0c147dd40f381e63fba07ac17d096103ce72f83011f9d03c60c6800481d729fc56c83471769039e309872e81c70e6c23281a081bb37743668ddb035e085a06dc16129f903665be89990e5a02e45bd86890db60364032871881b30e2456040d386f6157c0b9871307ae201c43495ee81771c4c42f90d507ad02de43988710ffa447c8c28608815f1bc42b184e481473ce473d84e11e69027e8648b911f85015e2188056813b0fcc2c9409b85524caa041c393194d01ae041806a810b1b84042408f985e066203bc07706fa0de44ea407b94860df44ed4077837e28f203ac38907062972015c81b005501c653688f080a7014c75b8ef303723f62029c5f71dda071c732404d838e07246f44041818e0a4421083170816078a01ed2430e5d00ae7c9881b1d7e0cc47e0401f814a1092007cd3d009a0104651802b1a6e014c0078c59003e30d4080803d009e16fc2de85bb032a2fcc0388d2d07be1f24399809f03123202038c04d08d635040078c59009a11b40e28c18805700ac694804d0816010462e8ca280a701340078c5909be13846a0846b1a5900f60158d29009a00f461a803f199600ec5f980531a6e03d422585bb0582102c0078c5909e2083c3a7906d1a5a02045168d4709c2342437e894c80a703d42058163041e01fa026c00f18b201c4651804d007a00ec61a8bf3031601ea026c00f18b201c465181af1a8201dc69e853b009a34dc2c881ad1a4a01d469885bd0b761c8c2bf847509b634b41f883df0f6e014a03ac0711946003c03a8c5880ef01c4651800f00f63162038c02b1a52013469b8167081a01c42cd852c80e300ac694804d1a6e) (ReplayFast.packedGroup 6 0x76c0c08131248e566c54d81f700c212cc2e1822d08ca038c0cd816d236e10ec7e2844b16e108b6281846d18f101864d681db026202140c092472b362a6c22c870b0236143419684ab102e319c0308852845302140c08131248e566c924845882b315cc4d640858452492411489ad159e04c45d98181023629ec16d86e707122a1435780851432105c5a8867502b249e2114c9ad159e04c41464227973e43e48f842218aee148a10fc5570b99083e4d68f3306f6132a04ec09d041d03762208e110602037210bc33902fa0b94258416382c61152109c9d3137e0dfc4e386e70f2e4ad4a0c420f97f602d20e2c1c50e49082675b8fd9035a3cc2073c68d01cd080e2e0849f13f107fe15183a883bb077438641fd95de2b1c3cd8ad283f7195c11441a593d60de44e240f58ab203d44cc415781a2055a0a0c61d055d034e2ae8624801307fc51d81fd16e646144328021167a2bd4004816d034a2ed456780570282034c538400980422cf417081ff147607f45b9918510ca1f8c43390cf0e5a046c0ed80e70b02066c090800906f202d46a98bd51336034c5da8acf00ad002651d82c5230a21943cc8867219e45947978fa100120c2405a8d5317aa217434981fa83ff0084139815283fb0084915815280431cb40738339176a44540b6817502f20e3492491df04de1afc01b81fd034a00845098bd483fb1cb4073911502da0ce45da84170349079e25a906a83c70b2c067863a81e3061407841ab9fee405c0da8f42834b495c5b941a38ab2024633a84b70121065e5e082e300ed034e2dc819681871ce4405952f29ae087c15c834c816715ec1b640ad9e123a2c0d58e0c813b0df405a4057815a2e640d1805716222b2c4978823016a217c04e40ad9596068c02b8b1105c2034c0b68ce50e52046c33483910e5605fc069816d0e0e015c5888a0f015a48ac16280b509de15bca2980c30166121421c88668347015c588837906f60692069c1a303c62dec02b8b1101a62b2c056838305c202d41bc82a083c71cac0bf41a5815a02d20d1c3910af614dc3544057a492068c0d28b99071e078c50784172076413c2b7816d16f6067c8c290a900ad078e0d180b506fa4454893816d16f6067c50241a583462b2c56481a5141e105c2b785650cea43c20d2c1a3016a411c42f902d2901068e0bf872b1732068c9249127016a2dec5658ac9071212b4ad1806f06fa13aa0d1c8ed01b102b650780ad0236079c0bf872b09562e6416285a902fe25444a687d915be219c5c69165219e068ca8d81e30ade21741e0866d0b6e1a4c0fa8b7b248a3e9c2b894a50349068e3ec885f205a0c7c1d483810345079e08d86690b021c3443390cf058a079c24081fd171a07ec915856e83fb4834109937f0521079e334870d10ce433c0f381e3171a106490682130ade0ee4510829083c7078c2b781fb878219b421b81f52aed078e063910121720aec0fa81e283cf12142b78683018e42e420c957f03ea2e340f1c3b919a102b650780ad141e0b4c33e8adf171a078c30186a683c7146c14e80c70add02b60f180ad1719078e34f923a815b12048fa8867219e02b424c856e815b0f04336843703ea489a04ed1f5171a0274af78a0e813b10648c2856e806702b4019809d2029077e78c8e9d035a3e920e9cf271cf21c840e38f30838b1b1cab7405f953e0714582805f16062c040f181c5160a0e240e98afd0cde159493c41d39606074c58081c5160a04bc47541d38e5a2bec0e989e90cee071458286e707124be20e9cd53038a2c14527834703a62c0434481e70e06077c41941e7838a04bc58241d383a6078e3968afa83bf123c23841d3949e0d1c0e28b050dce16040e989e9208e21dc43241d3949e074c58081df10e61ff4a418817091e144c2b741df838a520458241d3838a2c143738f1315f21c242148352838b07143958afa838b2a7c7c7856f036e0af20e0c48b102d06fe0df8ed514ca3b620dfc1bf2036138c80641bf94ca47a20ddca7f06f20df458f8417143906c676888d31d89069635e83d129da4b6a0ccc6530cbe0a4a011c1c50045057658987d910ca1ff424786ff02971b845574141801e2cf208cc41502d201fa074c14b09f23bca06bc5710d71026e7fe8ff3099e396201ec2f3006d00ce1ff8401067d00c601989df01ae018c232819903360294074803d0192098416282af0752092c99991b50062046404d822e807b184c226841f08ae10b423b83a902ba178401e403393be035c031947d08ca06640cd80a501d2507c3958141027e00cc04a846907d64644064941f266657ca057c24b286901d6346872e801f01d436f804b05ba0de425a800f0c7a211ca9c400f80ea1b7c0258379096a003caf4407580ea26b4395804b05ba0de425a80af15ea1b9425786b4815f14f4025407580960de438888650fda02bc044837909b6069436c8ac915ea1c1c0d8871110d21cf41c0885f21aa01d489a95c315ad06c61bc871110ca1f8c8cc83b910be41a486a850f05ba0d7c97d864d02061cfc56b94a3157a147c08b8429141106961bc871110ca21a439e82dd096a41ac423864b0c7a01d406140af80960de43888865096a143c36f800f05ed01d60d390fc809702d403a804b0e52069405a8075009606c40148a49148202bc3958a44815f14443ec91c310ca02bc52341a58362)))) (q (q (ReplayFast.packedGroup 6 0x1c2423380b70002062c00184230636082c103846301fd000eaa987090ae210a447685510a8a218c0bd94a5248a1b4c0ed839908ce02dc000818b0cca0e7436286bd02ee046c0b6806729fa04f406b8093092e1d3c001847f0272344a001c13d0902002c025826907021cac2c082ad08da07cc514860103ea085c0018b5d004a00d41398a0901ba015c004856d05121dd406f860d0f2103765fe86870c160a347a68347057e3a6201acbc118de00d41e78774804b012c2228057004a472c487400184d206842a6804b01ba0ab40f9908b051e170c2938bb10001089e75d81af1e6d067e1168473044d05fe7c7872b02fe067c13a805700d60a4c0b98669133d0a4e0db8aac84eb015c395817f036e2b5a0e0c05f05ba26e2011c0230381098e16b8ffe83df07bc107844082971b6c0a54237874a018a10dc85508ee08dca0841f78d7e0cb20e4c55921562662011c1c9004506ce1758a2e8047008c6f581b31cf5070614984cc810f009c29d8faa81070e6c1ba921480934924024819700d1012620b806b0092020c04381f711da05f425885590fb2219443487fd0e7a086c0e08abe843726b403584850b16571c06641f7882e01240358083010e086c5aa918500d62b6443287fd290e07dc5d5421ba22a05b420b804900d6020c04392570fb2219442f87fd21aa285455f856f068e520ca948518810f01ac0108074810719a4043821b0702413c81d816d0712020c56b421b871a413c81d816d0435035625e950701a9086e475821b15ad021e1c6808726e621cc3cf8049290a47e416c81f7058a045c10183470679021e20b83810712413c0438ab303ee224c08b4087892a40ea041c56b2211012605a806b082e020c476804914d6021c53040498b8e01241c091f904e2076c16281f7069a0ea4131801317c501260358417230a217c86a902d26e629fc0248b9d29aa44443408a7702da15648d786190d7e09d2149c5f919f50a467c78c30822b11940cd811529750a3608b8aed0ba107e618c81f8804b1a1c30580248517264c7bd8896827341fc1f3813885131a244dd84a081431d2462f8288809b02840268eb70386385a144d33f1cf1072601181b50392378a118c0290205006e11380cf032e09f41d482310512075400d4289858a0ea41b19264850f44541c6806923be09c40ba8283838a004a13fc3470236260a101c261055d04d609a849700e9020e346808280d71a34035401b8406006a13ec2cd003509ee4fc801a8293052400d414f8d1a053a0fcc68d03f109e634684aa84ef1a3428242758d1a33f2133c2c70035098e346863884b3285c00d42578b82006a12ac5ff003507a60f4801a84a710fc00d424f887a006a125c4a700350926935801a848732bc00d42418d1a31aa11fc68d28bd08e63468a8e846f0d9c00d4015802a006a11ac7a30035081e3468206846742d400d4231a922006a117d0f3003508b61a9801a84531a3442b4227a276006a10bc68d0c6d07fe315801a83971a7400d41c58d36006a0cbc67d0035060633d801a82e319e400d41658946006a0acc49f003504d624c801a82631ca400d411b8e5a006a07fc68d0d0903ee353801a81ef1ca403540db87ca141a041c72f00d70e3c395870b00360db4924826b269a55bc36982f304e200f403583a728ba0e940c28189242a061c23a834d08de11cc07c824721ea0f341db8c3101fe00cc4d68c41174603dc43a8fcb1f5e404c6eb80fb0cc101aeab7838f04e200f417986d3269a09ac924836d0e561c54385801b010611cc23a90f5079a0edc6188b9f01fe004c03581310d0a0f84228846f04e20bcc137808f135a036c0ff811a82631f4c1628be3075101ae13882f30026072c23a846f006605f435f826f06b61a0403585dd0192023c4d6855701b633fc5f781311a422d3c1d4800b13da00ac1c581030f2a0a049698f7681ff17540b24083871e09c4ab7826b071e0adc07f89ed007a0bcc369826f013201a41f3801301060edc2ea946c807b0bc401e413186de375a08fca7914c6483c540411b866e131c0158c16811f11cc23a817502f21c2c36982f106d600dc0d0808f079a11441db403586b6065a009c6c7002500b601a802c8233095408f4023838e008a083c707076503fe1c990be81b31c5406c40b984b20462059c3e70c01018688f92371089006e030858100361cba042d2732901006e08d801b01661bcc1f18085163601842c0848b0172466c407858b10a64d148fe8085122e246c0c086e10c1102e604280610abe006c17440b3810a0184059801b06c102ce042818100c2160424586e10052246c48b8b0f011204d43f587ed0fd24a0488f881110a2073c0e887112056162ca638171102e28dc3d9837e810b0604030838f283e07142ac80b3010a2de4924810714e50216030858109160e3ca0f8523038a0b9409a82271da901860c0806102620564042406180c204c404280ff16f202e425b91fb023503fe10b81310302021403080ff161e0566244811a81ff0604014811a810b02140ac8bb300c22e5c9248b3b107e0602042c15917662a6c0428b3b01fe018405c8b97096a060437682db130a411c51c81f78d0201a20acc21708b102160b9832906f20b74320863f06ca1ebca614061830204c4042822902b2018408d92470d7e00a4acd91df1675018604284b7135a) (ReplayFast.packedGroup 6 0x11dc1ea80150d52142c324818d003a1b1c379831d135a30c41d18018803b04c42bd848109fe00543548429085e142c23b942707aa1c24ae1801d054a1304010cc31135a00662408485010e15bc34986910ac6143c25a87ef036e2ae200ac4810af604c421484770d8a12fc26295c3186250b41ce89ad090a516c2b78929004e158c09d8f48802706bc0a28c3f015625fc7588e911446161c02891548017002c07b82190026006488a8021015209bc1d4826b055e477c034935d05e60a0a009c0190092002c88a83a5061e00cc2868c0b04de09c40ba8037030a05f40c381cd02da004c07b826b055e08d400a84fb048e156403e8071023e274c06989c6806709bc138911502ea00dc187818902fa01240c3839b0016004c07b826b055e477c12386c70da601f406d81c9135a3cccb03402183d2006607b8075001700f404c82c9058a49248ef81eb05e61b4c1d3811b04de15643098581222a05b400980f70e160d6c1389127006e16742cc83a300aa002c036818b004200cc01d804f1ee6006478f8fbf1b8603941408212803308f401f80730032084c1408dcd07fa372a027c8bb116a01bc46d403f807e013c79b8e151b95013e01f944b1e7500ee0058f271fa63f547558dc71f6a3da407283fd009e00ec5924033801601e42398475083a0a8c1db8a29047200cc04f807b007e020417f8fd681033c7ca258fbe80f73c246d98f7101ca00ec8aa4079815a028417f814c804309bc17980370da61b1c35f82b90b0204b407e8a13012a08fc22d80330bf6141c4f68a2900f20d24010837d024a12440ad40799ff63cfc7e18f751b9e0384533406d84de477c1798271006e0b1416583a70026075c4798201078a026a02ac03d0132184c13791df05e609c401b82c50da60b2c1d3911508ca0b5407188f3011e044201ec613222a004c0ed803d004641c423293f7011a170c02480e311e6112c04d403d8102492488a861303b601b42da93f70092046c0548013054603b41d182c904de01548ef86bf0d8e0bcc01e80b3019609041d780a70bce01c41a48f3f17ca4012036c70b0b5a11b48ef80810d7e1b1c85085a5222a16b408480a908da03dc151826f23be1b1c179803d0166035a02ac97d28de0ea2015c19b08ca0672009d12700da09f407b807500f21564041806d222a05b48ef82f30da61b1c1c0826f074609f415c80f70b32167400985070b9e0a8c62b802b004319a4387832b10be40b40fe8575224a0082015c06d23be004c179838104de01e42ce80f70d8e020c2e78c5704fa0a8c30983a300aa0084334870d0056219c0618aee80ab01e403691df0d8e020c36985990026141c179838104de16742e78c572492156488a816d05b20b141d3827d07121a245648405016e01ec439911d00aa03542b7401380f244541c08475002501e61c0806d05920b14165911523be020c1d38179007a008c13782f30d8e171413e82a3016603440b6924903d61afc07b807501ce000406b80a708da50344a785e7012e170c2868078812f0e0406c80b7041101e603a866900422f3c03c86ff10b2214c06190e1223e025cb058bae81af09f403a800101ce0e9c01182a3074619a415c80cb232612041f680d7037e00ac56640d781b21a62068c27d074e03dc03a814f0451020e036827d01ee01d403691df0e1607dc1c0826b0106119416283a70c262eb44a740b787020e24081811706fa0a9c05a4097a1f606ea041d0f9252501b61c0806d0106020692480490c2609ac0ed83a905660464412943518fa01a42e18081089e0682041c38104de477c179911502f200dc036924904d603dc0248083030e06241a68247016e025c115824d00ea005403484fb039603d410d828a816f0d348ef80f7206601d4143408384de477c179911502f200dc924826b01ee1c2c1d4811918fa01d421384fb069a094c09c847680db0e0404c911523be0bcc36986c704de09ac07b804902fa05e42bf80370c7611d42398157011e01b404181d50a0e45d41e4408f84d61c2c1f0808e8133477c17986d304de4924135870b056a167c02483a90566078c068847508e604641ac8037076e058404c40a788da058c2e1409983420f84479401384d60adc31d815503d205d40bc91df04de01a401b80990da627b41f38013076e257411c409387023c2c09381ad166d023e053826b29c2149c159406d84de44540ba817923be1b1c924808f006e088c23294c501b5019e5e49163024500d63808c89035e06c2012c05f0382345c897400398de0d1c03b40018852554c43190f90002491436286d30ae21544a52955302f605dc21488630a8a046c2338067006a000c2d68299225a04e435894f3040e175c0fc40038ae2554c214886303b6000401192450236019c067854508ce00d403f82690cca1b1439588ed027a12042368a95004a05ac1d18003055d00d616481fa804b008c0b6807f010204ac1d482b9058a0a8c02e8025036a082434c8bc0804b012c01a802480bb017403b82091e4e071c73c406783b6154421485710eda035a001d553000215c40ed8023054615140f685510e3a10a40bb94a5023605ec3848581075206843ad8c7d015e21b409e806d25c6125c108907904e628240ef81f1057e183c11d8be51efd00061cc81db248a1b1436985710aa25294aa9817b0852218c2a288ed0236)) (q (ReplayFast.packedGroup 6 0x9c02f8967004901e61c08017003200240ed827900f2013c013834703ca020c04580010ae6143408a813d0212384203cc01703b609e41c0801900de19a404c837925de472c432816d02e61e640cd812100f20c2204cc019009501e60008078812f123c041408d85c6040a01ac0350a26027203fc9ad011a0242020c0c70d0602fc03f812b025201042a7820d002e092a03fc683018e2c9c0d081d503b20e9c03f951b16c211e204ac4c904950046008814a8127004409a409180220972047c011043d00260088008811b004407a408b80220572043c0110a81020e008825a8103004458c407d802203c203dc01102a501e600880ea80eb0044591407380221732038c01101990016008800480df0044499406d80222662035c01102dd01a60088bc080cf00445e84063802227d202fc011149901760088af480b70044481405580222cf2028c0110afd013e0088aae8093004458f403d8022248a018c011123d00b60088ad8804f004452e40258022274a00ec0111439005e0088074802b05640b2810c802304c4395801700220074391857b02fe009400e857d0022005400b872b0e4615ec0bf802d21f2009c00e8015002e1cac391857b02fe122c2a340278022005c00a801d00d61cac391857b02fe00b42379059135a016c0d38026805b0094016848b1d6500b60d6802789163cb2012c48b1fa9007600a8011003a0e4447b820903a606d40d78eaa803b3e3c00a90f9072200c200bc72b0049005600a8723002a00442be8c310af605fc0ea8017027e009c0c48fea802f076c2454015873e00540ea8049027d005600881db00d6014ca0f818922520c547f7401180d600f400880170e56030400a945b0d8e1b142858315074a0c740c98185073e185a00ac391002e00f406080110e5651f401887250d8e1b14016804f002a4d1c324853f04ee063418e832112d6014400e854280a30e8c83c8140809f005c01e80c10022008c01880a928fa1cac618806b062a060c5c9888326ba1f4c01fc20f04c5005e47e80118e46507c390803d0e461cac2bd817f00d61c1c61880c1091626b400b808b0ab200442c6811d0b2d00462ac858d039a00448258848807b00fc01e804f07220b1407c8195031e15ec018404f807a0e44894403d82fe1cac7c7803f026600f41bc806b009500f633480510e1a219443487e30e7a01ac395803d044a00ca01ec04f0996162c0b38481077200f2028c06b009e2c1c28987d92386219424e890e809f158c2af8b06807f3e3c01f40498de615f4a2d403f80d600fc0358035036e01da01fc72b01dd00d60d2837d06f6294200fd185006500462bf8723002206cc245817e8023148c08d80190a4616b42d185990e56302c000803f243200440198b6f006a31e463380a5179a062c2a6804b0fb203cc433886501b2433c3f18091164500460249219073a148c2d685a30b32302c0008581183a2ec401f8431255e107c7cd91930eda007c156936502c6050c0cd8b930b6608540258b59078e2fc40088bbf01ca0afc3b9837d0f9620c424681af015501262918c1d176200fc6058049009e1664011404f8002002c02780a90306043c2cc85a30b5a017402892af260219fc0898c71009601541e3405d8002002c0278bcd015216640c1810f172653e495783a90b6651bc151804b00ba015603881b50125014601980352be60322027c59900c501262918c0b280a1664018403f807e046c291403f807e30c4073404780022c7201fc1690a5250ac1d285232566166463e83a3073203045c781ab0f4a1a4c0ef403d818e0aec083403982e602ec3884033803200e4395803300bd00e600c805f007200ce01989088077091408540398032017c01d8173026200e44d6403b8076017c0988ab3005205fa01dc9ad002a04c43ec88690e7a44e449b856e807319a49524033803200cc02f8039125e0b8c05a40398066017c51f80390a922ad201cc1e100022aca019c03300722ad402f803b090e0dec02391a0807700cc55e86db00722ad401d866902a20a1201dc197006600e455a805f04c20d7445f81228073046c02f8039090e0dec309803a807319a40198abd0db6238447282f502a204bc419815f00721d94193403b8cd21a240198abd0db6076c38a95a30b6220f41c0855910ce2194000880b0ffa019c2548add0ade180c0c8403380be0e14373803300ca430a019c11b00be0b8c1c286e7008626b4500856524b219bc6a98b64805b041424d40279de23acc0dc8fd4804b0a4403a401d837a089a009c01500ea0884291801d0aa6009c0be818f031a14fc0bb84bf085e26b4240801326ce11da009c01504fa482c918848100260ea49d08476802712fc1cc80130a9a45d401640138702120458b816d0a1a1c24019844105560ab45b7824f06ba19940b8804b004a087441880131b5100ce025822d178202744b28076805b12040168538804f088482d8522804309f407d401dac02148a00cc38d0015005624080152bfe15ec9a386c50aa6006200ac4b9002900662bd89ad28b60c9200ac015026215ec24084ff085211dc1ea86a90a16006435b95c3054a3e3c01040199f1e007401386c7090215ec27f86a92b860a94214850b08ee0f544d6813118620062013c13100d615ec240850b081230c44d6804b090a177c1bc805e803b04c42bd84810852) (q (ReplayFast.packedGroup 6 0x24005800f005221a439e88650ffa1fb40088005073e001c039800d0aa600cc00182f5135a162c241807b0bde022436f805b0039003e002839f000e01cc0068553006619d41c08ac924b10026002800d0012000a006c005000e0e7c047800b0732000c44185230182014491581ef209602f410780e880174924001c005073e001c039800b0066154c0368019009600141cf800700e6002c01985530a460e6400980511fda3f34915800280170064002918510be40b41c0804b001601bc00f8011001e0d1c36f806703ce013a005c005000e0e044d68ac90aca1c6a002c9ad000e00140388523003600342ac80510182005c019918510d21cf42c681cd004201ca002c0071592006c005800d0ab226b402880c1002e00cc33a8005039a24542579258800b000400385230016156413e89ad0752001400a853b10920e842ed84cb08ea16241c380a324f2015a00bc00104fa060404982430aa6558c88680c5081e043400b83a88037002c025801b074a001c6278005001a01449998013004314ec424401f935a01bc008800f0dbe117c42984b500c1003e008800f00a9004e00380131359006e000801f001a09f41d4801b039a002c2ac8020802f024c00b4021800e26b40ee885f10d21cf42c6820f00e20114265401f8002003413e83a903b207540e68559135a05c412b802104861204019858f0c86203a00dc001000e003455d819e802701c42a484ca801b002c0068013003e00040cb827d04060984849801a803f0004009800b001a065c00383a5266608dc627801e8027000413e8013004600541d440238002004c005800d000e09f40ea8c0b012a008a009c001001600344d680130046099c02040138002001c13e8c0b219a004c1d440238002002c00680070182065c13e802f23de26b404880230752220c01b81470562155c30b40238002065c00383a5046e007e002818f2359004e0008197045e09ec0a488908023001c041400d8002001c13e89ad001a0ea494c8c0b0022014c048820f09750046000827d001a0ea40039299002201340038c0b253226b4048820f1c423ffc0e18ed68023051c0c48007181601f44d680a90a9a012c04880f2801b0004003827d074a004400690cd183605a405c820508aa0922006c001001a001c1d289ad266600540488007135a082401a826280234ccc011400d801a001c03f400d874a26b42ef8007266600fa003c00104fa26b40088709000e571c8288b57085258042bb817b02ee012c00683a918fa46dc8d98023021208b429c85df088605c4012400d8002001c00895c70096414c828818d097e15dc214870904fa0e641d8822d02e207140e58249001a48c400984f508ba2fc2006c0010022571c1d881cb08521c241168399000e012c2bb9601135a177c00180588013000438483991106007a003c001002209f4aff905120a615dc0bd8177031a002400684c1000e1d6c2a68443073231fa004c00100222d5cb00817100120ec401340298e2240ac0354027800209f401383a92356033c086401f894a08b200ec9ad0a2a419c4c1803b0b19004600c8011003a48ac019401d803e01d405889ac8023007c00e8029135a157c00880870071004602a8031007a018c00886770e1a219443487fd0e7a00044d6855f0a2a48049a24029803e26b400e855f003e47f400ec02d0092268c00e401f935a006400f8387071212bc9468aa2803f00044d685650052007c56b86db0a2a49e455291db0cca096200fc9ad0aca00a400c86e7010a440c55281010cea19dc019922b003e000437389ad0aca00a413e82e3122a2c342b3898309da09fc1bf81d1039e12041ff8603048a1ecc12a874504662232014c9ad233621c43594027800209f424d402586f20df404e806900ee0994487401f963a286c0218ad6802f00040c085532ac6061c1364009800205c40ac81ff0041001e16790508003005c0048019000e48ac01982510002011c0128008800300240038017004a48ac00f801910be40b400040078032002400b8027000e0194000c29500025572003c02700121a24003808c800315ac0008aa2804f19a485b80090d12009c0038019052a2ab2013c019001227cc012c38700ca002400b829509d24dcc2b5800115ad002600c8009002e00940008048804b005c012800900aa013c013803300620bd4334870d096e219c432880b0fda125c1688d57121e06a4041402783b600040248b9d004e022c2868136804f461442f90d510ca1f8c43390cf03464442004c02506b6002402e80272456354c01988930101009e012800906b619a400b81db010e040c41e825f10ce09e43c48027070200ac0b6885b05b200a40d091e1064100a60ed812908ca0284000904a804f097c3d680268013005c0148008804b00640258025068600640378017001219a40ed805f24560b14019807906f24bbc432827907321e641018307061202bc96c81f502420674000875303322f3450483d1068101e6027918510ca1ff4a4194c7012d017e00c806f002e0024034883d10ca217c3fe906900f2017c0279483102e144404b40798462018a012c01900de005c00481db00f257cc034883d10be41a4012805f0461009600c801703b601e4af98069107a217c834802510ca01bc004804f00220d1c13c8d1b2635017e4b3825f24be009e000802c804b) (ReplayFast.packedGroup 0 0x10236001c4d6800b0122001c4d6800f00e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34032 : (runProg 6 (evenMask 217) (s34032,get4 s34032 0) p34032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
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
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h42 h46 h58 h62 h64 h78 h87 h91 h94 h96 h103 h106 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u117 (R u103 (R u87 Z2848 87) 103) 117)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s34032 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R Z7791 u46 46),(R u1 Z4 1)⟩,⟨Z887,(R Z5135 u124 124),Z887,Z887⟩,⟨(R u4 Z1838 4),(R Z6014 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2665 u119 119),(R Z6936 u94 94),(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u68 Z162 68),(R Z4129 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1093,Z5397,Z1093,Z1093⟩,⟨Z2030,(R Z6253 u94 94),Z2030,Z2030⟩,⟨(R u117 Z2786 117),Z7197,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4366 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1300,Z5528,Z1300,Z1300⟩,⟨Z2236,(R Z6478 u46 46),Z2236,Z2236⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z7392 u46 46),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨Z645,(R Z4663 u124 124),Z645,Z645⟩,⟨Z1553,Z5797,Z1553,Z1553⟩,⟨Z2454,Z6664,Z2454,Z2454⟩,⟨Z3498,Z7567,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3782,(R Z7849 u46 46),(R u65 Z22 65)⟩,⟨Z919,Z5173,Z919,Z919⟩,⟨(R u117 Z1903 117),Z6078,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2690,Z7028,Z2690,Z2690⟩⟩,⟨⟨(R u1 Z181 1),(R Z4178 u124 124),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u87 Z1160 87),(R Z5422 u91 91),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u103 Z2065 103),Z6306,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u128 Z2903 128),(R Z7238 u94 94),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z440,Z4418,Z440,Z440⟩,⟨(R Z1339 u94 94),Z5566,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2275,Z6524,Z2275,Z2275⟩,⟨(R u128 Z3243 128),Z7438,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4690,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u96 Z1649 96),(R Z5820 u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2491,(R Z6738 u94 94),Z2491,Z2491⟩,⟨Z3583,(R (R Z7648 u46 46) u94 94),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3830,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),(R Z5318 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1955,Z6150,Z1955,Z1955⟩,⟨(R u53 Z2725 53),(R Z7091 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4291,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R (R Z1207 u23 23) u32 32),(R Z5473 u91 91),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R u121 Z2123 121),Z6340,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2935 121),Z7262,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4600,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1367,Z5673,Z1367,Z1367⟩,⟨Z2334,(R Z6557 u94 94),Z2334,Z2334⟩,⟨Z3351,(R Z7464 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z721 15),Z5074,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u42 Z1729 42),(R Z5844 u124 124),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6826,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3635,(R Z7701 u46 46),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3874,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5355,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1975,Z6206,Z1975,Z1975⟩,⟨(R u117 Z2751 117),Z7173,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4321 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1248 57),(R (R Z5491 u91 91) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,(R Z6409 u94 94),Z2198,Z2198⟩,⟨(R u57 Z3003 57),Z7298,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4629,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1470 u61 61),Z5693,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2407,Z6606,Z2407,Z2407⟩,⟨Z3417,Z7516,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z819 1),(R Z5097 u91 91),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u103 Z1796 103),Z5954,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2607,Z6901,Z2607,Z2607⟩,⟨Z3707,(R (R Z7750 u46 46) u94 94),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3741,Z7818,(R u1 Z9 1)⟩,⟨Z897,Z5159,Z897,Z897⟩,⟨(R u68 Z1854 68),Z6030,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2669,Z6943,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z166 68),Z4135,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1101,Z5402,Z1101,Z1101⟩,⟨Z2046,Z6266,Z2046,Z2046⟩,⟨(R u53 Z2808 53),(R Z7205 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4375,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1311 u58 58),Z5552,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2240,(R Z6493 u94 94),Z2240,Z2240⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7402,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4672,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u15 Z1572 15),Z5802,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2472,(R Z6676 u46 46),Z2472,Z2472⟩,⟨Z3531,Z7586,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3793,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z944 87),Z5178,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6094,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2698,Z7048,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z212 65),(R Z4254 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1167 87),(R Z5426 u91 91),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2071,Z6314,Z2071,Z2071⟩,⟨(R u57 Z2920 57),Z7245,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4483,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1344,Z5571,Z1344,Z1344⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6537 u94 94),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7445 u94 94),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4697 u124 124),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5825 u124 124),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2495,(R Z6783 u94 94),Z2495,Z2495⟩,⟨Z3591,Z7673,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3840,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5323 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1962,Z6162,Z1962,Z1962⟩,⟨(R u53 Z2731 53),Z7122,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z277,Z4295,Z277,Z277⟩,⟨(R u96 (R u87 Z1213 87) 96),(R Z5477 u91 91),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨(R Z2131 u106 106),Z6358,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2939 121),Z7272,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4606,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1403,(R Z5677 u124 124),Z1403,Z1403⟩,⟨Z2345,(R Z6562 u94 94),Z2345,Z2345⟩,⟨Z3357,Z7480,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z725 15),Z5081,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1744,(R Z5851 u124 124),Z1744,Z1744⟩,⟨Z2560,(R Z6845 u94 94),Z2560,Z2560⟩,⟨Z3644,Z7720,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3878,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5360 u124 124),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u103 Z2007 103),Z6214,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z7182,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4338 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1256,(R (R Z5496 u91 91) u124 124),Z1256,Z1256⟩,⟨Z2213,Z6426,Z2213,Z2213⟩,⟨(R u57 Z3013 57),Z7304,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4636,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1487,Z5698,Z1487,Z1487⟩,⟨(R u15 Z2414 15),Z6622,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3424,(R Z7522 u94 94),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z843 65),Z5103,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1808 103),Z5970,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2611,(R Z6907 u94 94),Z2611,Z2611⟩,⟨Z3716,(R Z7756 u94 94),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,(R Z7827 u46 46),(R u1 Z13 1)⟩,⟨Z905,Z5164,Z905,Z905⟩,⟨(R u68 Z1862 68),Z6046,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2677,Z6989,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z170 68),Z4162,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1123 u94 94),Z5407,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2054 u39 39),Z6276,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2869,(R Z7217 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z421 65),Z4398,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,(R Z5556 u124 124),Z1328,Z1328⟩,⟨(R u42 Z2245 42),Z6502,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R Z7424 u94 94),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4676,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 (R u87 Z1588 87) 96),Z5807,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2481,Z6682,Z2481,Z2481⟩,⟨Z3550,(R Z7595 u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,Z5183,Z970,Z970⟩,⟨Z1924,Z6122,Z1924,Z1924⟩,⟨(R Z2714 u124 124),(R Z7072 u94 94),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z225,Z4259,Z225,Z225⟩,⟨(R (R u87 Z1178 87) u119 119),(R Z5445 u91 91),(R (R u87 Z1178 87) u119 119),(R (R u87 Z1178 87) u119 119)⟩,⟨Z2082,Z6326,Z2082,Z2082⟩,⟨(R u57 Z2927 57),(R Z7251 u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z506 15),Z4496,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1349,Z5576,Z1349,Z1349⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6545 u94 94),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3317,(R Z7450 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z713 15),(R Z4712 u124 124),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u65 Z1692 65),(R Z5832 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u128 Z2499 128),Z6790,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3599,Z7679,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3858,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),Z5331,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1967,Z6178,Z1967,Z1967⟩,⟨(R u117 Z2738 117),(R Z7129 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u103 (R u87 Z323 87) 103),(R Z4302 u124 124),(R u103 (R u87 Z323 87) 103),(R u103 (R u87 Z323 87) 103)⟩,⟨(R u96 Z1222 96),(R Z5482 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),Z6374,(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R u121 Z2943 121),(R Z7279 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4611 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1419 u32 32),Z5683,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u78 Z2378 78),Z6581,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3375,Z7499,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z767 15),(R Z5085 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1763 u106 106),(R Z5857 u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2582 u58 58),Z6858,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3674,(R Z7728 u46 46),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3882,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),Z5385,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2016 103),Z6224,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2759 53),Z7186,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4349 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),(R (R Z5503 u91 91) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2220,Z6442,Z2220,Z2220⟩,⟨(R u121 Z3036 121),(R Z7357 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z614 15),Z4648,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R Z1497 u94 94),Z5704,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u103 Z2429 103),Z6642,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3471,Z7533,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z854 65),Z5110,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1825 4),Z5986,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2635,Z6914,Z2635,Z2635⟩,⟨Z3722,(R (R Z7764 u46 46) u94 94),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,(R Z7838 u46 46),(R u1 Z17 1)⟩,⟨Z914,Z5168,Z914,Z914⟩,⟨Z1871,(R Z6061 u94 94),Z1871,Z1871⟩,⟨Z2681,Z7004,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z174 68),Z4169,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1127 u94 94),(R Z5412 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2059 103),Z6286,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2883 u64 64),Z7227,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4406,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1335 u94 94),Z5561,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u42 Z2256 42),Z6514,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7430 u46 46),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4681 u124 124),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5815 u124 124),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u128 Z2486 128),(R Z6694 u46 46),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3566,(R Z7633 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨(R u4 Z980 4),Z5189,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1948 u46 46),Z6134,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2718 u124 124),Z7079,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R Z250 u14 14),Z4282,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1182,(R Z5449 u91 91),Z1182,Z1182⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z6333 u46 46),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u121 Z2931 121),(R Z7255 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z523,Z4511,Z523,Z523⟩,⟨Z1361,(R Z5581 u124 124),Z1361,Z1361⟩,⟨(R Z2321 u61 61),(R Z6550 u94 94),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3325,Z7456,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z717 15),(R Z4725 u124 124),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1712,Z5839,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6820,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3613,(R Z7692 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3862,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),Z5336,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1971,(R Z6193 u94 94),Z1971,Z1971⟩,⟨(R u117 Z2747 117),(R Z7141 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4310,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1235,(R Z5487 u91 91),Z1235,Z1235⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z6390,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨Z2999,(R Z7287 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z574 68),Z4619,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5688,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2401,Z6590,Z2401,Z2401⟩,⟨Z3384,Z7509,Z3384,Z3384⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5093 u91 91),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R Z1788 u39 39),Z5865,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2600,(R Z6878 u46 46),Z2600,Z2600⟩,⟨Z3691,(R Z7738 u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3886,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1084,Z5390,Z1084,Z1084⟩,⟨(R (R u103 Z2026 103) u119 119),Z6238,(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,⟨(R u117 Z2780 117),(R Z7192 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4354 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1293,Z5524,Z1293,Z1293⟩,⟨Z2225,Z6462,Z2225,Z2225⟩,⟨Z3060,(R Z7366 u46 46),Z3060,Z3060⟩⟩,⟨⟨(R u78 Z633 78),Z4658,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u62 Z1507 62),Z5792,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2439,(R Z6657 u46 46),Z2439,Z2439⟩,⟨Z3489,(R Z7557 u46 46),Z3489,Z3489⟩⟩,⟨⟨Z877,Z5130,Z877,Z877⟩,⟨(R u4 Z1833 4),Z5998,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2649,(R Z6928 u46 46),Z2649,Z2649⟩,⟨Z3729,Z7784,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,(R Z7792 u46 46),(R u1 Z6 1)⟩,⟨Z888,Z5137,Z888,Z888⟩,⟨(R u68 Z1848 68),Z6018,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,Z6937,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z163 68),(R Z4130 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1098,Z5398,Z1098,Z1098⟩,⟨Z2041,(R Z6254 u94 94),Z2041,Z2041⟩,⟨(R u117 Z2789 117),(R Z7198 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4367 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1302,(R Z5529 u124 124),Z1302,Z1302⟩,⟨Z2237,Z6482,Z2237,Z2237⟩,⟨(R (R Z3075 u58 58) u64 64),Z7395,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4664 u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u15 Z1565 15),Z5798,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2459,Z6666,Z2459,Z2459⟩,⟨Z3500,Z7576,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3784,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z938 u23 23),Z5174,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u117 Z1905 117),Z6082,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2691,(R Z7031 u46 46),Z2691,Z2691⟩⟩,⟨⟨(R u1 Z186 1),(R Z4179 u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1161 87),(R Z5423 u91 91),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u103 Z2066 103),(R Z6309 u94 94),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2904,Z7239,Z2904,Z2904⟩⟩,⟨⟨(R u42 Z450 42),Z4419,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R Z1340 u94 94),Z5567,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6526,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u128 Z3247 128),Z7439,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u15 Z706 15),Z4692,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5822,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u128 Z2492 128),(R Z6760 u46 46),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3585,(R Z7649 u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3833,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),(R Z5319 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1957,(R Z6154 u46 46),Z1957,Z1957⟩,⟨(R u53 Z2726 53),Z7107,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z268 78),Z4292,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1208 u32 32),(R Z5474 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2125 121),Z6342,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2936 121),Z7263,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z546,Z4601,Z546,Z546⟩,⟨Z1394,Z5674,Z1394,Z1394⟩,⟨Z2336,(R Z6558 u94 94),Z2336,Z2336⟩,⟨Z3352,(R Z7475 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z722 15),Z5076,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1735,Z5846,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6830,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3639,Z7703,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3875,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1056 117),Z5356,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1976,Z6210,Z1976,Z1976⟩,⟨(R (R u117 Z2752 117) u119 119),Z7176,(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4322 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1250 57),(R Z5493 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2207,(R Z6410 u94 94),Z2207,Z2207⟩,⟨(R u57 Z3010 57),Z7301,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4633,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1471 u61 61),Z5694,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u15 Z2408 15),Z6610,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3418,Z7517,Z3418,Z3418⟩⟩,⟨⟨(R u1 Z823 1),(R Z5098 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1799,Z5958,Z1799,Z1799⟩,⟨Z2608,Z6902,Z2608,Z2608⟩,⟨Z3710,(R Z7751 u94 94),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3756,Z7821,(R u1 Z10 1)⟩,⟨Z899,Z5160,Z899,Z899⟩,⟨(R u68 Z1857 68),Z6034,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2671,(R Z6949 u94 94),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z167 68),Z4158,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1105,Z5403,Z1105,Z1105⟩,⟨(R Z2051 u39 39),Z6270,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u53 Z2817 53),Z7206,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z404 1),Z4386,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1313 u58 58),Z5553,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2241,(R Z6494 u94 94),Z2241,Z2241⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7408,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4673,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1575 u23 23) u32 32),Z5803,(R (R Z1575 u23 23) u32 32),(R (R Z1575 u23 23) u32 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6677,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3546,(R Z7588 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3794,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z950 87),Z5179,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6110,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2704,Z7050,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z213 65),(R Z4256 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u87 Z1169 87),(R Z5427 u91 91),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2072,Z6316,Z2072,Z2072⟩,⟨(R u57 Z2921 57),(R Z7248 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4488,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1346,Z5572,Z1346,Z1346⟩,⟨(R Z2293 u124 124),(R Z6538 u94 94),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7447 u94 94),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u15 Z710 15),Z4705,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u1 Z1663 1),Z5827,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 Z2496 128),Z6784,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3593,(R Z7674 u46 46),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z88,Z3841,Z88,Z88⟩,⟨(R u68 Z1004 68),(R (R Z5324 u91 91) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1963,Z6170,Z1963,Z1963⟩,⟨(R u53 Z2732 53),Z7123,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z281,Z4296,Z281,Z281⟩,⟨(R u96 (R u87 Z1216 87) 96),(R (R Z5478 u91 91) u124 124),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨(R u42 Z2138 42),(R Z6361 u94 94),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2940 121),Z7273,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4608,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1404,Z5679,Z1404,Z1404⟩,⟨Z2346,Z6570,Z2346,Z2346⟩,⟨Z3359,(R Z7483 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z731 15),Z5082,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1760 u106 106),Z5853,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2572,Z6850,Z2572,Z2572⟩,⟨Z3647,(R Z7723 u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3879,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5362,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u103 Z2008 103),(R Z6217 u46 46),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2756 53),Z7183,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4342 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),(R Z5498 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2215,Z6430,Z2215,Z2215⟩,⟨(R u57 Z3014 57),Z7340,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z595,(R Z4637 u124 124),Z595,Z595⟩,⟨Z1490,(R Z5699 u124 124),Z1490,Z1490⟩,⟨(R u15 Z2417 15),Z6630,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3430,(R Z7525 u94 94),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z845 65),Z5106,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,Z5974,Z1815,Z1815⟩,⟨Z2613,Z6908,Z2613,Z2613⟩,⟨Z3718,(R (R Z7759 u46 46) u94 94),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3761,(R Z7833 u46 46),(R u1 Z14 1)⟩,⟨Z908,Z5165,Z908,Z908⟩,⟨(R u68 Z1863 68),Z6050,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2678,(R Z6992 u94 94),Z2678,Z2678⟩⟩,⟨⟨(R u68 Z171 68),Z4164,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1124 u94 94),Z5408,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2055 u39 39),(R Z6278 u46 46),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2878,Z7220,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z422 65),Z4401,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1329,Z5558,Z1329,Z1329⟩,⟨Z2248,Z6506,Z2248,Z2248⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),Z7425,(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨(R u78 Z691 78),Z4678,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u87 Z1594 87),(R Z5808 u124 124),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u128 Z2483 128),(R Z6689 u46 46),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3551,(R Z7601 u46 46),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R Z5184 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1937,Z6126,Z1937,Z1937⟩,⟨Z2715,Z7073,Z2715,Z2715⟩⟩,⟨⟨Z228,Z4266,Z228,Z228⟩,⟨(R (R u87 Z1179 87) u119 119),(R Z5446 u91 91),(R (R u87 Z1179 87) u119 119),(R (R u87 Z1179 87) u119 119)⟩,⟨Z2083,Z6328,Z2083,Z2083⟩,⟨(R u57 Z2928 57),(R Z7252 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z509,(R Z4501 u124 124),Z509,Z509⟩,⟨Z1353,Z5577,Z1353,Z1353⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6546 u94 94),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3319,Z7453,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z714 15),Z4718,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u65 Z1694 65),Z5834,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u128 Z2500 128),Z6797,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3601,(R Z7682 u46 46),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3859,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),Z5332,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1968,Z6182,Z1968,Z1968⟩,⟨(R u117 Z2739 117),(R Z7131 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z334,(R Z4303 u124 124),Z334,Z334⟩,⟨(R u96 Z1223 96),(R Z5483 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),Z6378,(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R u121 Z2944 121),Z7280,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4612 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1420 u32 32),(R Z5684 u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u78 Z2383 78),Z6582,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3378,Z7501,Z3378,Z3378⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5087,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1764 u106 106),Z5859,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2585 u58 58),Z6861,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3675,(R Z7735 u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3883,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1076,Z5386,Z1076,Z1076⟩,⟨(R u103 Z2018 103),Z6226,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2760 53),Z7189,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4350 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),(R Z5505 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2222,Z6450,Z2222,Z2222⟩,⟨(R u121 Z3037 121),(R Z7359 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4653,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1498 u94 94),(R Z5706 u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u103 Z2432 103),Z6646,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3472,(R Z7535 u46 46),Z3472,Z3472⟩⟩,⟨⟨Z859,(R Z5112 u124 124),Z859,Z859⟩,⟨(R u4 Z1827 4),(R Z5989 u94 94),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2637,Z6917,Z2637,Z2637⟩,⟨Z3725,(R Z7772 u46 46),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,(R Z7843 u46 46),(R u1 Z18 1)⟩,⟨Z915,(R Z5169 u124 124),Z915,Z915⟩,⟨(R u53 Z1879 53),(R Z6062 u94 94),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2683,(R Z7005 u46 46),Z2683,Z2683⟩⟩,⟨⟨Z175,Z4171,Z175,Z175⟩,⟨(R Z1128 u94 94),Z5414,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2060 103),Z6294,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u128 Z2896 128),(R Z7228 u94 94),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4407,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1336 u94 94),Z5562,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u42 Z2258 42),(R Z6517 u46 46),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7431,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4682 u124 124),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u96 Z1640 96),Z5817,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2487,Z6702,Z2487,Z2487⟩,⟨Z3568,Z7640,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3826,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),(R Z5191 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1949 u46 46),Z6138,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2721 53),Z7083,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z251,Z4283,Z251,Z251⟩,⟨Z1195,(R Z5450 u91 91),Z1195,Z1195⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z6334 u46 46),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u121 Z2932 121),Z7259,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4512,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1362,Z5583,Z1362,Z1362⟩,⟨Z2325,(R Z6552 u94 94),Z2325,Z2325⟩,⟨Z3331,(R Z7457 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z718 15),(R Z4726 u124 124),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u42 Z1717 42),(R Z5840 u124 124),(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6821,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3620,(R (R Z7693 u46 46) u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3866,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1018,(R Z5337 u124 124),Z1018,Z1018⟩,⟨Z1972,(R Z6194 u94 94),Z1972,Z1972⟩,⟨(R u117 Z2748 117),Z7142,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4311,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1239 57),(R Z5488 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z6394,Z2189,Z2189⟩,⟨(R u57 Z3000 57),(R Z7288 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4620,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1447,Z5689,Z1447,Z1447⟩,⟨Z2402,Z6592,Z2402,Z2402⟩,⟨Z3412,Z7510,Z3412,Z3412⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z5094 u91 91),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1789,(R Z5867 u124 124),Z1789,Z1789⟩,⟨Z2602,Z6884,Z2602,Z2602⟩,⟨Z3692,(R (R Z7744 u46 46) u94 94),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3915 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1087,Z5393,Z1087,Z1087⟩,⟨(R (R u103 Z2027 103) u119 119),Z6242,(R (R u103 Z2027 103) u119 119),(R (R u103 Z2027 103) u119 119)⟩,⟨(R u117 Z2782 117),Z7193,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4355 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1294,Z5525,Z1294,Z1294⟩,⟨Z2230,Z6470,Z2230,Z2230⟩,⟨Z3061,Z7367,Z3061,Z3061⟩⟩,⟨⟨(R u78 Z634 78),Z4660,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u62 Z1509 62),(R Z5793 u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u103 Z2441 103),(R Z6658 u46 46),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3491,(R Z7561 u46 46),Z3491,Z3491⟩⟩,⟨⟨Z879,Z5131,Z879,Z879⟩,⟨(R u4 Z1834 4),Z6002,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2660 u119 119),Z6929,(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3730,Z7785,Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3738,Z7794,(R u1 Z7 1)⟩,⟨Z892,Z5157,Z892,Z892⟩,⟨(R u68 Z1851 68),Z6020,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2667,Z6941,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z164 68),(R Z4131 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1099,Z5399,Z1099,Z1099⟩,⟨Z2044,Z6260,Z2044,Z2044⟩,⟨(R Z2805 u126 126),Z7199,(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4368 u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1305,Z5531,Z1305,Z1305⟩,⟨Z2238,Z6484,Z2238,Z2238⟩,⟨(R (R Z3078 u58 58) u64 64),Z7400,(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4669,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1566,(R Z5799 u124 124),Z1566,Z1566⟩,⟨Z2461,(R Z6673 u46 46),Z2461,Z2461⟩,⟨Z3505,(R Z7578 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u23 23),(R Z5175 u124 124),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u117 Z1907 117),(R Z6086 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2692,Z7038,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z202 65),Z4187,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1163 87),(R Z5424 u91 91),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2067,(R Z6310 u94 94),Z2067,Z2067⟩,⟨(R u128 Z2905 128),Z7243,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u42 Z456 42),Z4420,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1342,Z5568,Z1342,Z1342⟩,⟨(R Z2290 u106 106),(R Z6533 u94 94),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3263 u119 119),Z7441,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨(R u15 Z707 15),Z4693,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5823,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2493,Z6761,Z2493,Z2493⟩,⟨Z3586,(R Z7656 u46 46),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3835,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),(R Z5320 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1959,Z6158,Z1959,Z1959⟩,⟨(R u53 Z2728 53),(R Z7108 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z269 78),Z4293,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u96 (R u87 Z1210 87) 96),(R Z5475 u91 91),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨(R u121 Z2126 121),Z6350,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2937 121),(R Z7268 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4602,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1396,Z5675,Z1396,Z1396⟩,⟨Z2342,(R Z6560 u94 94),Z2342,Z2342⟩,⟨Z3353,Z7476,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z723 15),Z5079,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1739,(R Z5847 u124 124),Z1739,Z1739⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6831,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3641,(R Z7708 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3876,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1058 117),Z5358,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2004 103),Z6212,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2753,(R Z7178 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z352 4),(R Z4323 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1251 57),(R Z5494 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2210,Z6418,Z2210,Z2210⟩,⟨(R u57 Z3011 57),Z7302,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4634,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1472 u61 61),(R Z5695 u124 124),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u15 Z2411 15),(R Z6614 u46 46),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3420,(R Z7518 u46 46),Z3420,Z3420⟩⟩,⟨⟨Z833,(R (R Z5099 u91 91) u124 124),Z833,Z833⟩,⟨(R u103 Z1802 103),Z5962,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2609,Z6905,Z2609,Z2609⟩,⟨Z3712,(R Z7754 u94 94),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3758,(R Z7823 u46 46),(R u1 Z11 1)⟩,⟨Z901,Z5161,Z901,Z901⟩,⟨(R u68 Z1859 68),Z6038,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2672,Z6950,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z168 68),Z4159,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1114,Z5404,Z1114,Z1114⟩,⟨(R Z2052 u39 39),Z6272,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2859,Z7212,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z415 65),Z4394,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1316,Z5554,Z1316,Z1316⟩,⟨Z2242,Z6498,Z2242,Z2242⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),Z7412,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z685 78),Z4674,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 (R u87 Z1581 87) 96),(R Z5804 u124 124),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6678,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3547,(R Z7592 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3795,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z956 87),(R Z5180 u124 124),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u117 Z1914 117),Z6114,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2705,Z7068,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z218 65),Z4257,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1172 87),(R (R Z5428 u91 91) u124 124),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2073,Z6318,Z2073,Z2073⟩,⟨(R u57 Z2922 57),(R Z7249 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4491,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1347,Z5573,Z1347,Z1347⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6541 u94 94),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7448 u94 94),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u15 Z711 15),Z4707,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1680,Z5828,Z1680,Z1680⟩,⟨(R u128 Z2497 128),Z6787,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3595,Z7675,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3854,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5326 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1965,Z6174,Z1965,Z1965⟩,⟨(R u53 Z2735 53),(R Z7124 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z304 u23 23) u39 39),Z4298,(R (R Z304 u23 23) u39 39),(R (R Z304 u23 23) u39 39)⟩,⟨(R u96 (R u87 Z1217 87) 96),(R Z5480 u91 91),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨(R u42 Z2140 42),(R Z6362 u94 94),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2941 121),(R Z7274 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4609 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1410,Z5680,Z1410,Z1410⟩,⟨Z2347,Z6578,Z2347,Z2347⟩,⟨Z3372,(R Z7484 u46 46),Z3372,Z3372⟩⟩,⟨⟨Z758,Z5083,Z758,Z758⟩,⟨Z1761,(R Z5854 u124 124),Z1761,Z1761⟩,⟨Z2576,Z6851,Z2576,Z2576⟩,⟨Z3649,Z7724,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3880,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5382,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u103 Z2010 103),(R Z6218 u46 46),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2757 53),(R Z7184 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4344 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),(R (R Z5500 u91 91) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,(R Z6434 u46 46),Z2217,Z2217⟩,⟨(R u57 Z3015 57),(R Z7353 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z599,(R Z4638 u124 124),Z599,Z599⟩,⟨(R Z1495 u94 94),Z5701,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u15 Z2420 15),Z6634,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3467,(R (R Z7527 u46 46) u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u65 Z849 65),Z5108,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z5978,Z1818,Z1818⟩,⟨Z2623,Z6912,Z2623,Z2623⟩,⟨Z3719,(R Z7760 u94 94),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,Z7835,(R u1 Z15 1)⟩,⟨Z911,Z5166,Z911,Z911⟩,⟨(R u68 Z1864 68),Z6054,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2679,(R (R Z6997 u46 46) u94 94),Z2679,Z2679⟩⟩,⟨⟨(R u68 Z172 68),Z4167,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1125,(R Z5409 u124 124),Z1125,Z1125⟩,⟨Z2056,Z6282,Z2056,Z2056⟩,⟨(R Z2880 u64 64),(R Z7223 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4403,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1330,Z5559,Z1330,Z1330⟩,⟨(R u42 Z2254 42),Z6510,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3211,Z7428,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z693 78),Z4679,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1637 96),(R Z5811 u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2484,(R Z6690 u46 46),Z2484,Z2484⟩,⟨Z3555,(R Z7608 u46 46),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),Z5186,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1945 u46 46),(R Z6129 u94 94),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2716 u124 124),Z7077,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z238,Z4267,Z238,Z238⟩,⟨(R (R u87 Z1180 87) u119 119),(R Z5447 u91 91),(R (R u87 Z1180 87) u119 119),(R (R u87 Z1180 87) u119 119)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6330,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R Z7253 u46 46) u94 94),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u15 Z512 15),Z4509,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1355,(R Z5578 u124 124),Z1355,Z1355⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6548 u94 94),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3321,Z7454,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z715 15),Z4719,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u65 Z1700 65),(R Z5836 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2502,Z6800,Z2502,Z2502⟩,⟨Z3603,(R Z7688 u94 94),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3860,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),Z5333,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1969,Z6186,Z1969,Z1969⟩,⟨(R u117 Z2740 117),(R (R Z7133 u46 46) u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4304 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1226 96),(R Z5484 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R u42 Z2160 42) u58 58),Z6382,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u121 Z2945 121),(R Z7283 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4617,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1431 96),Z5686,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u78 Z2389 78),Z6584,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3380,(R Z7502 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5088 u91 91),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1765,(R Z5861 u124 124),Z1765,Z1765⟩,⟨Z2598,(R Z6870 u46 46),Z2598,Z2598⟩,⟨Z3677,(R Z7736 u94 94),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3884,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1079,(R Z5387 u124 124),Z1079,Z1079⟩,⟨(R u103 Z2021 103),Z6234,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u62 (R u53 Z2761 53) 62),Z7190,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4352 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1288,(R (R Z5507 u91 91) u124 124),Z1288,Z1288⟩,⟨Z2223,(R Z6453 u94 94),Z2223,Z2223⟩,⟨(R u121 Z3039 121),Z7364,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4654,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1499,Z5789,Z1499,Z1499⟩,⟨(R u103 Z2435 103),Z6654,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3481,Z7537,Z3481,Z3481⟩⟩,⟨⟨Z864,Z5114,Z864,Z864⟩,⟨(R u4 Z1828 4),(R Z5990 u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2639,Z6923,Z2639,Z2639⟩,⟨Z3726,Z7782,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,(R Z7844 u46 46),(R u65 Z20 65)⟩,⟨Z916,Z5171,Z916,Z916⟩,⟨(R u53 Z1888 53),Z6070,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2684,Z7006,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z176 1),Z4172,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1156 87),(R Z5416 u124 124),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u103 Z2061 103),Z6298,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u128 Z2899 128),(R Z7234 u46 46),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4410 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1337 u94 94),(R Z5563 u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2267,(R Z6518 u46 46),Z2267,Z2267⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7434 u94 94),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4683 u124 124),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5818,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u128 Z2488 128),Z6717,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3572,Z7641,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3827,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),(R Z5313 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1950 u46 46),Z6146,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2722 53),Z7086,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z254 u14 14),Z4287,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1198,(R (R Z5451 u91 91) u124 124),Z1198,Z1198⟩,⟨(R u57 Z2095 57),(R Z6336 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),Z7260,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4596,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1363,(R Z5585 u124 124),Z1363,Z1363⟩,⟨Z2328,(R (R Z6553 u46 46) u94 94),Z2328,Z2328⟩,⟨Z3337,Z7458,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z719 15),(R Z4728 u124 124),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u42 Z1720 42),Z5842,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6823,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3629,(R Z7694 u94 94),Z3629,Z3629⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3868,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1023,Z5339,Z1023,Z1023⟩,⟨Z1973,(R Z6196 u94 94),Z1973,Z1973⟩,⟨(R u117 Z2749 117),(R Z7163 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4312,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),(R Z5489 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,Z6402,Z2194,Z2194⟩,⟨(R u57 Z3001 57),Z7290,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4622,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1450,(R Z5690 u124 124),Z1450,Z1450⟩,⟨Z2404,Z6594,Z2404,Z2404⟩,⟨Z3413,(R Z7512 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z814 1),(R Z5095 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u39 39),(R Z5870 u124 124),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2605,Z6886,Z2605,Z2605⟩,⟨Z3694,(R Z7745 u94 94),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3954,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1088,(R Z5394 u124 124),Z1088,Z1088⟩,⟨(R (R u103 Z2028 103) u119 119),Z6246,(R (R u103 Z2028 103) u119 119),(R (R u103 Z2028 103) u119 119)⟩,⟨(R u117 Z2783 117),Z7195,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z384,(R Z4356 u91 91),Z384,Z384⟩,⟨Z1296,Z5526,Z1296,Z1296⟩,⟨Z2233,Z6473,Z2233,Z2233⟩,⟨Z3072,Z7385,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z635 78),(R Z4661 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u62 Z1518 62),Z5795,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u103 Z2444 103),(R Z6660 u46 46),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3493,(R Z7562 u46 46),Z3493,Z3493⟩⟩,⟨⟨Z882,Z5132,Z882,Z882⟩,⟨(R u4 Z1836 4),Z6006,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2661 u119 119),Z6934,(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3732,(R Z7787 u46 46),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3739,(R Z7812 u46 46),(R u1 Z8 1)⟩,⟨Z895,Z5158,Z895,Z895⟩,⟨(R u68 Z1853 68),Z6022,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2668,(R Z6942 u46 46),Z2668,Z2668⟩⟩,⟨⟨(R u68 Z165 68),Z4134,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1100,(R Z5400 u124 124),Z1100,Z1100⟩,⟨Z2045,Z6262,Z2045,Z2045⟩,⟨(R u53 Z2807 53),Z7204,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z396 1),Z4374,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1310 u58 58),Z5551,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2239,Z6486,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7401 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4671,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u15 Z1569 15),Z5801,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2463,(R Z6674 u46 46),Z2463,Z2463⟩,⟨Z3506,(R Z7584 u46 46),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z941,Z5177,Z941,Z941⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6092,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2693,Z7042,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z206 65),Z4188,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1166 87),(R Z5425 u91 91),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2068,(R Z6312 u94 94),Z2068,Z2068⟩,⟨(R Z2908 u119 119),(R Z7244 u46 46),(R Z2908 u119 119),(R Z2908 u119 119)⟩⟩,⟨⟨(R Z461 u14 14),Z4480,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1343,(R Z5569 u124 124),Z1343,Z1343⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6534 u94 94),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u128 Z3298 128),(R Z7444 u94 94),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u15 Z708 15),Z4696,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5824,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u128 Z2494 128),Z6781,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3589,(R Z7663 u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3837,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),(R Z5322 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1961,Z6160,Z1961,Z1961⟩,⟨(R u53 Z2729 53),Z7119,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z274 78),Z4294,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u87 Z1212 87),(R Z5476 u91 91),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u121 Z2128 121),Z6354,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2938 121),Z7269,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4604,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1398,Z5676,Z1398,Z1398⟩,⟨Z2344,(R Z6561 u94 94),Z2344,Z2344⟩,⟨Z3355,(R Z7479 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z724 15),Z5080,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1741,Z5849,Z1741,Z1741⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6839 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3642,Z7718,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3877,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u117 Z1059 117),Z5359,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2005 103),Z6213,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2754 53),Z7179,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4334 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1254 57),(R Z5495 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2212,Z6422,Z2212,Z2212⟩,⟨(R u57 Z3012 57),(R Z7303 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4635,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1473 u61 61),Z5697,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2413,Z6618,Z2413,Z2413⟩,⟨Z3422,Z7520,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z840 65),(R Z5101 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1803 103),Z5966,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2610,Z6906,Z2610,Z2610⟩,⟨Z3713,(R (R Z7755 u46 46) u94 94),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,Z7825,(R u1 Z12 1)⟩,⟨Z903,(R Z5162 u124 124),Z903,Z903⟩,⟨(R u68 Z1860 68),Z6042,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2673,Z6983,Z2673,Z2673⟩⟩,⟨⟨(R u68 Z169 68),Z4160,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1121,(R Z5405 u124 124),Z1121,Z1121⟩,⟨(R Z2053 u39 39),Z6274,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2865,Z7216,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z418 65),Z4396,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1317,Z5555,Z1317,Z1317⟩,⟨(R u42 Z2243 42),Z6501,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z7414,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4675,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1583 96),Z5806,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6680,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3548,(R (R Z7593 u46 46) u94 94),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3797,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u91 91),Z5182,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1917 117),Z6118,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2713 u124 124),Z7071,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u65 Z219 65),Z4258,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R u87 Z1177 87) u119 119),(R Z5430 u91 91),(R (R u87 Z1177 87) u119 119),(R (R u87 Z1177 87) u119 119)⟩,⟨Z2076,Z6322,Z2076,Z2076⟩,⟨(R u57 Z2926 57),(R Z7250 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z493,Z4493,Z493,Z493⟩,⟨Z1348,(R Z5574 u124 124),Z1348,Z1348⟩,⟨Z2295,(R Z6542 u94 94),Z2295,Z2295⟩,⟨(R u128 (R (R Z3311 u124 124) u126 126) 128),(R (R Z7449 u46 46) u94 94),(R u128 (R (R Z3311 u124 124) u126 126) 128),(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4710 u124 124),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u65 Z1689 65),Z5831,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2498,(R Z6789 u46 46),Z2498,Z2498⟩,⟨Z3596,(R Z7678 u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3856,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),Z5328,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1966,Z6176,Z1966,Z1966⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7128 u94 94),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u103 (R u87 Z317 87) 103),(R Z4301 u124 124),(R u103 (R u87 Z317 87) 103),(R u103 (R u87 Z317 87) 103)⟩,⟨(R u96 Z1219 96),(R Z5481 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u42 Z2151 42),Z6370,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2942 121),Z7275,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4610 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1415 u32 32),Z5681,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2376,Z6580,Z2376,Z2376⟩,⟨Z3373,Z7490,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z765 15),Z5084,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1762 u106 106),Z5856,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2581 u58 58),Z6854,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3651,(R Z7727 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3881,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),Z5383,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2012 103),Z6222,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z7185,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4346 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),(R Z5502 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2219,Z6440,Z2219,Z2219⟩,⟨Z3024,(R Z7356 u94 94),Z3024,Z3024⟩⟩,⟨⟨(R u15 Z612 15),Z4646,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R Z1496 u94 94),(R Z5702 u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2428,(R Z6638 u46 46),Z2428,Z2428⟩,⟨Z3470,(R Z7528 u94 94),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z851 65),Z5109,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1822 4),Z5982,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2634,(R Z6913 u46 46),Z2634,Z2634⟩,⟨Z3721,(R (R Z7763 u46 46) u94 94),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R Z7837 u46 46),(R u1 Z16 1)⟩,⟨Z913,Z5167,Z913,Z913⟩,⟨Z1865,Z6058,Z1865,Z1865⟩,⟨Z2680,(R Z6998 u94 94),Z2680,Z2680⟩⟩,⟨⟨(R u68 Z173 68),Z4168,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1126 u94 94),Z5411,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2058 103),Z6284,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2881 u64 64),Z7224,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4405,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1334,Z5560,Z1334,Z1334⟩,⟨(R u42 Z2255 42),Z6512,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7429,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z696 78),Z4680,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1638 96),Z5813,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2485,(R Z6692 u46 46),Z2485,Z2485⟩,⟨Z3559,(R Z7623 u46 46),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R Z5187 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1946 u46 46),(R Z6130 u94 94),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2717 u124 124),(R Z7078 u46 46),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R Z249 u14 14),Z4278,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R (R u87 Z1181 87) u119 119),(R Z5448 u91 91),(R (R u87 Z1181 87) u119 119),(R (R u87 Z1181 87) u119 119)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6332,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2930 121),(R Z7254 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z517,Z4510,Z517,Z517⟩,⟨Z1358,Z5580,Z1358,Z1358⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6549 u94 94),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3323,Z7455,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z716 15),Z4720,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1706,Z5838,Z1706,Z1706⟩,⟨Z2507,Z6803,Z2507,Z2507⟩,⟨Z3606,(R Z7691 u94 94),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3861,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),Z5334,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1970,Z6190,Z1970,Z1970⟩,⟨(R u117 Z2741 117),(R Z7134 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4309,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1228 96),(R (R Z5485 u91 91) u124 124),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),(R Z6386 u46 46),(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R u121 Z2981 121),Z7284,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4618,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1432 96),Z5687,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z6585 u46 46),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3382,Z7503,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z797 78),(R Z5090 u91 91),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1787 u39 39),(R Z5863 u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2599,(R Z6874 u46 46),Z2599,Z2599⟩,⟨Z3690,(R (R Z7737 u46 46) u94 94),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3885,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1082,Z5389,Z1082,Z1082⟩,⟨(R (R u103 Z2024 103) u119 119),Z6236,(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7191,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4353 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1291,Z5523,Z1291,Z1291⟩,⟨Z2224,(R Z6454 u94 94),Z2224,Z2224⟩,⟨(R (R Z3050 u91 91) u124 124),Z7365,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u78 Z632 78),Z4656,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1505,Z5790,Z1505,Z1505⟩,⟨(R u103 Z2438 103),Z6656,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3488,(R Z7553 u46 46),Z3488,Z3488⟩⟩,⟨⟨Z871,Z5129,Z871,Z871⟩,⟨(R u4 Z1831 4),Z5994,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2647,Z6927,Z2647,Z2647⟩,⟨Z3727,(R Z7783 u46 46),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,Z7846,(R u65 Z21 65)⟩,⟨Z917,Z5172,Z917,Z917⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6074,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2689,(R Z7027 u46 46),Z2689,Z2689⟩⟩,⟨⟨(R u1 Z180 1),Z4175,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1158 87),(R Z5419 u91 91),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u103 Z2062 103),Z6302,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u128 Z2902 128),Z7235,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z436,Z4417,Z436,Z436⟩,⟨Z1338,Z5565,Z1338,Z1338⟩,⟨Z2273,Z6522,Z2273,Z2273⟩,⟨(R Z3237 u61 61),Z7435,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4684 u124 124),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5819,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u128 Z2490 128),(R Z6721 u94 94),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3575,(R Z7643 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3829,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),(R Z5315 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1951,Z6148,Z1951,Z1951⟩,⟨(R u53 Z2724 53),Z7089,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z262 78),Z4290,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z5453 u91 91),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R u121 Z2121 121),Z6338,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2934 121),(R Z7261 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4599,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1364,Z5672,Z1364,Z1364⟩,⟨Z2330,(R (R Z6554 u46 46) u94 94),Z2330,Z2330⟩,⟨Z3341,Z7459,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z720 15),(R Z5073 u91 91),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u42 Z1726 42),Z5843,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6825 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3632,Z7699,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3873,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),Z5354,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1974,Z6202,Z1974,Z1974⟩,⟨(R u117 Z2750 117),(R Z7167 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4314 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1244 57),(R Z5490 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2196,Z6406,Z2196,Z2196⟩,⟨(R u57 Z3002 57),(R Z7297 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4624,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1469 u61 61),Z5692,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u15 Z2405 15),Z6602,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3415,Z7513,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z817 1),(R Z5096 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1791 u39 39),(R Z5914 u94 94),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2606,Z6898,Z2606,Z2606⟩,⟨Z3696,(R Z7749 u94 94),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4127,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1090,Z5396,Z1090,Z1090⟩,⟨(R (R u103 Z2029 103) u119 119),Z6250,(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,⟨(R u117 Z2785 117),Z7196,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z387,(R (R Z4358 u91 91) u124 124),Z387,Z387⟩,⟨Z1299,Z5527,Z1299,Z1299⟩,⟨Z2235,Z6474,Z2235,Z2235⟩,⟨(R (R Z3073 u58 58) u64 64),Z7389,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨Z644,(R Z4662 u124 124),Z644,Z644⟩,⟨(R (R Z1521 u14 14) u32 32),Z5796,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R Z2450 u79 79),Z6662,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3495,Z7564,Z3495,Z3495⟩⟩,⟨⟨Z885,Z5134,Z885,Z885⟩,⟨(R u4 Z1837 4),Z6010,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2662 u119 119),Z6935,(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3733,Z7788,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34032 ok34032)
